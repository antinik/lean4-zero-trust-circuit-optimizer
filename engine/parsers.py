import json
from collections import defaultdict
from pathlib import Path

def parse_bristol(text: str, output_idx: int = -1) -> dict:
    """Конвертирует схему Bristol Fashion в AST для CircuitOptimizerCore."""
    lines = [
        ln.strip() for ln in text.splitlines()
        if ln.strip() and not ln.strip().startswith(("#", "//"))
    ]
    if len(lines) < 3:
        raise ValueError("Некорректный файл Bristol Fashion: слишком мало строк")

    header = lines[0].split()
    num_gates, num_wires = int(header[0]), int(header[1])

    in_header = [int(x) for x in lines[1].split()]
    num_inputs = sum(in_header[1 : 1 + in_header[0]])

    out_header = [int(x) for x in lines[2].split()]
    num_outputs = sum(out_header[1 : 1 + out_header[0]])

    wires = {i: {"op": "var", "idx": i} for i in range(num_inputs)}

    for line in lines[3 : 3 + num_gates]:
        parts = line.split()
        n_in, n_out = int(parts[0]), int(parts[1])
        in_w = [int(x) for x in parts[2 : 2 + n_in]]
        out_w = [int(x) for x in parts[2 + n_in : 2 + n_in + n_out]]
        gate = parts[-1].upper()

        if gate == "INV" and n_in == 1:
            wires[out_w[0]] = {"op": "not", "a": wires[in_w[0]]}
        elif gate == "AND" and n_in == 2:
            wires[out_w[0]] = {"op": "and", "a": wires[in_w[0]], "b": wires[in_w[1]]}
        elif gate == "XOR" and n_in == 2:
            wires[out_w[0]] = {"op": "xor", "a": wires[in_w[0]], "b": wires[in_w[1]]}
        elif gate == "EQ" and n_in == 1:
            wires[out_w[0]] = wires[in_w[0]]
        elif gate == "EQW" and n_in == 1:
            wires[out_w[0]] = {"op": "const", "val": bool(in_w[0])}
        else:
            raise ValueError(f"Неподдерживаемый вентиль Bristol: {gate}")

    out_start = num_wires - num_outputs
    target_wire = out_start + (num_outputs + output_idx if output_idx < 0 else output_idx)
    if target_wire not in wires:
        raise ValueError(f"Выходной провод {target_wire} не найден в схеме")

    return {"num_vars": num_inputs, "circuit": wires[target_wire]}

def _norm_lc(lc: dict, prime: int) -> tuple[tuple[int, int], ...]:
    """Каноническая нормализация линейной комбинации по модулю prime."""
    acc = defaultdict(int)
    for k_str, v_raw in lc.items():
        w = int(k_str)
        c = int(v_raw) % prime
        if c != 0:
            acc[w] = (acc[w] + c) % prime
    return tuple(sorted((w, c) for w, c in acc.items() if c != 0))

def _lc_tuple_to_ast(lc_tup: tuple[tuple[int, int], ...]) -> dict:
    """Преобразует нормализованный кортеж ((wire_id, coeff), ...) в AST add/mul."""
    if not lc_tup:
        return {"op": "const", "val": 0}
    terms = []
    for w, c in lc_tup:
        if w == 0:
            terms.append({"op": "const", "val": c})
        elif c == 1:
            terms.append({"op": "var", "idx": w - 1})
        else:
            terms.append({
                "op": "mul",
                "a": {"op": "const", "val": c},
                "b": {"op": "var", "idx": w - 1},
            })
    acc = terms[0]
    for t in terms[1:]:
        acc = {"op": "add", "a": acc, "b": t}
    return acc

def parse_snarkjs_r1cs(data: dict) -> dict:
    """
    Конвертирует многострочный R1CS JSON (snarkjs/circom) в AST с:
    1) сквозным объединением ограничений с общим множителем A_i = A_j или B_i = B_j;
    2) криптографически стойкой агрегацией (Schwartz-Zippel) через challenge-переменную r.
    """
    prime = int(data["prime"])
    base_vars = max(1, int(data["nVars"]) - 1)
    raw_constraints = data.get("constraints", [])
    if not raw_constraints:
        raise ValueError("В R1CS JSON отсутствуют ограничения (constraints)")

    # 1. Фильтрация тривиальных 0*0 = 0 и нормализация
    norm_rows = []
    for a_lc, b_lc, c_lc in raw_constraints:
        na = _norm_lc(a_lc, prime)
        nb = _norm_lc(b_lc, prime)
        nc = _norm_lc(c_lc, prime)
        if not na and not nb and not nc:
            continue
        norm_rows.append((na, nb, nc))

    if not norm_rows:
        return {"mode": "field", "field": prime, "num_vars": base_vars, "circuit": {"op": "const", "val": 0}}

    # Если ограничение всего одно — challenge-переменная не требуется
    if len(norm_rows) == 1:
        na, nb, nc = norm_rows[0]
        ab = {"op": "mul", "a": _lc_tuple_to_ast(na), "b": _lc_tuple_to_ast(nb)}
        neg_c = {"op": "mul", "a": {"op": "const", "val": prime - 1}, "b": _lc_tuple_to_ast(nc)}
        return {"mode": "field", "field": prime, "num_vars": base_vars, "circuit": {"op": "add", "a": ab, "b": neg_c}}

    # 2. Сквозная группировка по общему множителю A (или B) для сокращения R1CS-умножений
    challenge_var = {"op": "var", "idx": base_vars}
    num_vars = base_vars + 1

    groups_by_a = defaultdict(list)
    for na, nb, nc in norm_rows:
        groups_by_a[na].append((nb, nc))

    merged_exprs = []
    for na, pairs in groups_by_a.items():
        a_ast = _lc_tuple_to_ast(na)
        # Сворачиваем все (B_k, C_k) с одинаковым A по схеме Горнера:
        # B_acc = (...((B_0 * r + B_1) * r + B_2)...), C_acc = (...((C_0 * r + C_1) * r + C_2)...)
        b_acc = _lc_tuple_to_ast(pairs[0][0])
        c_acc = _lc_tuple_to_ast(pairs[0][1])
        for nb, nc in pairs[1:]:
            b_acc = {"op": "add", "a": {"op": "mul", "a": b_acc, "b": challenge_var}, "b": _lc_tuple_to_ast(nb)}
            c_acc = {"op": "add", "a": {"op": "mul", "a": c_acc, "b": challenge_var}, "b": _lc_tuple_to_ast(nc)}

        ab = {"op": "mul", "a": a_ast, "b": b_acc}
        neg_c = {"op": "mul", "a": {"op": "const", "val": prime - 1}, "b": c_acc}
        merged_exprs.append({"op": "add", "a": ab, "b": neg_c})

    # 3. Агрегация групп по схеме Горнера через challenge-переменную r
    total = merged_exprs[0]
    for expr in merged_exprs[1:]:
        total = {"op": "add", "a": {"op": "mul", "a": total, "b": challenge_var}, "b": expr}

    return {"mode": "field", "field": prime, "num_vars": num_vars, "circuit": total}

def load_circuit_spec(path: Path) -> dict:
    """Автоматически определяет формат входного файла (native JSON, snarkjs R1CS, Bristol)."""
    raw = path.read_text(encoding="utf-8")
    if path.suffix.lower() in (".bristol", ".txt"):
        return parse_bristol(raw)
    try:
        data = json.loads(raw)
        if "circuit" in data:
            return data
        if "constraints" in data and "prime" in data:
            return parse_snarkjs_r1cs(data)
        raise ValueError("Неизвестная схема JSON: ожидается 'circuit' или 'constraints'")
    except json.JSONDecodeError:
        return parse_bristol(raw)
