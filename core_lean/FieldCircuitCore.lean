namespace PrivateFieldOptimizer

abbrev Fp (p : Nat) := Fin (p + 1)

def fpAdd {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val + b.val) % (p + 1), Nat.mod_lt _ (Nat.zero_lt_succ p)⟩

def fpMul {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val * b.val) % (p + 1), Nat.mod_lt _ (Nat.zero_lt_succ p)⟩

def fpZero (p : Nat) : Fp p :=
  ⟨0, Nat.zero_lt_succ p⟩

def fpOne (p : Nat) : Fp p :=
  if h : p = 0 then ⟨0, Nat.zero_lt_succ p⟩ else ⟨1, by omega⟩

theorem fpAdd_zero_left {p : Nat} (a : Fp p) :
    fpAdd (fpZero p) a = a := by
  ext
  simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpAdd_zero_right {p : Nat} (a : Fp p) :
    fpAdd a (fpZero p) = a := by
  ext
  simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpMul_zero_left {p : Nat} (a : Fp p) :
    fpMul (fpZero p) a = fpZero p := by
  ext
  simp [fpMul, fpZero]

theorem fpMul_zero_right {p : Nat} (a : Fp p) :
    fpMul a (fpZero p) = fpZero p := by
  ext
  simp [fpMul, fpZero]

theorem fpMul_one_left {p : Nat} (a : Fp p) :
    fpMul (fpOne p) a = a := by
  ext
  simp only [fpMul, fpOne]
  split
  · next hp => subst hp; have ha := a.isLt; omega
  · simp [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

theorem fpMul_one_right {p : Nat} (a : Fp p) :
    fpMul a (fpOne p) = a := by
  ext
  simp only [fpMul, fpOne]
  split
  · next hp => subst hp; have ha := a.isLt; omega
  · simp [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]

theorem fpMul_comm {p : Nat} (a b : Fp p) :
    fpMul a b = fpMul b a := by
  ext
  simp only [fpMul]
  rw [Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (a b c : Fp p) :
    fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  ext
  simp only [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpMul_left_distrib {p : Nat} (a b c : Fp p) :
    fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.left_distrib]

theorem fpMul_right_distrib {p : Nat} (a b c : Fp p) :
    fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  ext
  simp only [fpMul, fpAdd]
  rw [Nat.mod_mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.right_distrib]

abbrev Witness (p n : Nat) := Fin n → Fp p

inductive ArithGate (p n : Nat) : Type where
  | const : Fp p → ArithGate p n
  | var   : Fin n → ArithGate p n
  | add   : ArithGate p n → ArithGate p n → ArithGate p n
  | mul   : ArithGate p n → ArithGate p n → ArithGate p n
  deriving Repr, DecidableEq

def ArithGate.eval {p n : Nat} : ArithGate p n → Witness p n → Fp p
  | .const c, _ => c
  | .var i, w   => w i
  | .add a b, w => fpAdd (a.eval w) (b.eval w)
  | .mul a b, w => fpMul (a.eval w) (b.eval w)

def ArithGate.r1csConstraints {p n : Nat} : ArithGate p n → Nat
  | .const _ => 0
  | .var _   => 0
  | .add a b => a.r1csConstraints + b.r1csConstraints
  | .mul a b => a.r1csConstraints + b.r1csConstraints + 1

def ArithGate.mulDepth {p n : Nat} : ArithGate p n → Nat
  | .const _ => 0
  | .var _   => 0
  | .add a b => Nat.max a.mulDepth b.mulDepth
  | .mul a b => Nat.max a.mulDepth b.mulDepth + 1

def balanceArithMul {p n : Nat} : ArithGate p n → ArithGate p n → ArithGate p n
  | .mul a1 a2, b =>
    if b.mulDepth < a1.mulDepth then
      .mul a1 (.mul a2 b)
    else
      .mul (.mul a1 a2) b
  | a, .mul b1 b2 =>
    if a.mulDepth < b2.mulDepth then
      .mul (.mul a b1) b2
    else
      .mul a (.mul b1 b2)
  | a, b => .mul a b

def simplifyArithAdd {p n : Nat} : ArithGate p n → ArithGate p n → ArithGate p n
  | .const c, g => if c == fpZero p then g else .add (.const c) g
  | g, .const c => if c == fpZero p then g else .add g (.const c)
  | .mul a b, .mul c d =>
    if a == c then .mul a (.add b d)
    else if a == d then .mul a (.add b c)
    else if b == c then .mul b (.add a d)
    else if b == d then .mul b (.add a c)
    else .add (.mul a b) (.mul c d)
  | a, b => .add a b

def simplifyArithMul {p n : Nat} : ArithGate p n → ArithGate p n → ArithGate p n
  | .const c, g =>
    if c == fpZero p then .const (fpZero p)
    else if c == fpOne p then g
    else .mul (.const c) g
  | g, .const c =>
    if c == fpZero p then .const (fpZero p)
    else if c == fpOne p then g
    else .mul g (.const c)
  | a, b => balanceArithMul a b

def optimizeArithStep {p n : Nat} : ArithGate p n → ArithGate p n
  | .const c => .const c
  | .var i   => .var i
  | .add a b => simplifyArithAdd (optimizeArithStep a) (optimizeArithStep b)
  | .mul a b => simplifyArithMul (optimizeArithStep a) (optimizeArithStep b)

def optimizeArithIter {p n : Nat} : Nat → ArithGate p n → ArithGate p n
  | 0, g     => g
  | k + 1, g =>
    let g' := optimizeArithStep g
    if g' == g then g else optimizeArithIter k g'

def optimizeArith {p n : Nat} (g : ArithGate p n) : ArithGate p n :=
  optimizeArithIter (g.r1csConstraints + 2) g

theorem balanceArithMul_sound {p n : Nat} (a b : ArithGate p n) (w : Witness p n) :
    (balanceArithMul a b).eval w = fpMul (a.eval w) (b.eval w) := by
  cases a with
  | mul a1 a2 =>
    simp only [balanceArithMul]
    split
    · simp [ArithGate.eval, fpMul_assoc]
    · rfl

  | const _ | var _ | add _ _ =>
    cases b with
    | mul b1 b2 =>
      simp only [balanceArithMul]
      split
      · simp [ArithGate.eval, fpMul_assoc]
      · rfl
    | _ => rfl

theorem simplifyArithAdd_sound {p n : Nat} (a b : ArithGate p n) (w : Witness p n) :
    (simplifyArithAdd a b).eval w = fpAdd (a.eval w) (b.eval w) := by
  cases a with
  | const c =>
    simp only [simplifyArithAdd, ArithGate.eval]
    split
    · next h => rw [eq_of_beq h, fpAdd_zero_left]
    · rfl
  | var i =>
    cases b with
    | const c =>
      simp only [simplifyArithAdd, ArithGate.eval]
      split
      · next h => rw [eq_of_beq h, fpAdd_zero_right]; rfl
      · rfl
    | _ => rfl
  | add g1 g2 =>
    cases b with
    | const c =>
      simp only [simplifyArithAdd, ArithGate.eval]
      split
      · next h => rw [eq_of_beq h, fpAdd_zero_right]; rfl
      · rfl
    | _ => rfl
  | mul a1 a2 =>
    cases b with
    | const c =>
      simp only [simplifyArithAdd, ArithGate.eval]
      split
      · next h => rw [eq_of_beq h, fpAdd_zero_right]; rfl
      · rfl
    | mul b1 b2 =>
      simp only [simplifyArithAdd]
      split
      · next h => have ha := eq_of_beq h; subst ha; simp only [ArithGate.eval]; rw [fpMul_left_distrib]
      · split
        · next h => have ha := eq_of_beq h; subst ha; simp only [ArithGate.eval]; rw [fpMul_left_distrib, fpMul_comm (a1.eval w) (b1.eval w)]
        · split
          · next h => have hb := eq_of_beq h; subst hb; simp only [ArithGate.eval]; rw [fpMul_left_distrib, fpMul_comm (a2.eval w) (a1.eval w)]
          · split
            · next h => have hb := eq_of_beq h; subst hb; simp only [ArithGate.eval]; rw [fpMul_left_distrib, fpMul_comm (a2.eval w) (a1.eval w), fpMul_comm (a2.eval w) (b1.eval w)]
            · rfl
    | _ => rfl

theorem simplifyArithMul_sound {p n : Nat} (a b : ArithGate p n) (w : Witness p n) :
    (simplifyArithMul a b).eval w = fpMul (a.eval w) (b.eval w) := by
  cases a with
  | const c =>
    simp only [simplifyArithMul, ArithGate.eval]
    split
    · next h => rw [eq_of_beq h, fpMul_zero_left]; rfl
    · split
      · next h => rw [eq_of_beq h, fpMul_one_left]
      · rfl

  | var _ | add _ _ | mul _ _ =>
    cases b with
    | const c =>
      simp only [simplifyArithMul, ArithGate.eval]
      split
      · next h => rw [eq_of_beq h, fpMul_zero_right]; rfl
      · split
        · next h => rw [eq_of_beq h, fpMul_one_right]; rfl
        · rfl
    | _ => simp [simplifyArithMul, balanceArithMul_sound, ArithGate.eval]

theorem optimizeArithStep_sound {p n : Nat} (g : ArithGate p n) (w : Witness p n) :
    (optimizeArithStep g).eval w = g.eval w := by
  induction g with
  | const _ => rfl
  | var _ => rfl
  | add a b iha ihb =>
    simp only [optimizeArithStep, ArithGate.eval]
    rw [simplifyArithAdd_sound, iha, ihb]
  | mul a b iha ihb =>
    simp only [optimizeArithStep, ArithGate.eval]
    rw [simplifyArithMul_sound, iha, ihb]

theorem optimizeArithIter_sound {p n : Nat} (k : Nat) (g : ArithGate p n) (w : Witness p n) :
    (optimizeArithIter k g).eval w = g.eval w := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [optimizeArithIter]
    split
    · rfl
    · rw [ih, optimizeArithStep_sound]

theorem optimizeArith_sound {p n : Nat} (g : ArithGate p n) (w : Witness p n) :
    (optimizeArith g).eval w = g.eval w :=
  optimizeArithIter_sound _ g w

#print axioms optimizeArith_sound

end PrivateFieldOptimizer
