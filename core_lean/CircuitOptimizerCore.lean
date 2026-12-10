namespace PrivateCircuitOptimizer

abbrev Env (n : Nat) := Fin n → Bool

inductive Gate (n : Nat) : Type where
  | const : Bool → Gate n
  | var   : Fin n → Gate n
  | not   : Gate n → Gate n
  | and   : Gate n → Gate n → Gate n
  | xor   : Gate n → Gate n → Gate n
  deriving Repr, DecidableEq

def Gate.eval {n : Nat} : Gate n → Env n → Bool
  | .const b, _ => b
  | .var i, x   => x i
  | .not g, x   => !(g.eval x)
  | .and a b, x => a.eval x && b.eval x
  | .xor a b, x => bne (a.eval x) (b.eval x)

def Gate.mulDepth {n : Nat} : Gate n → Nat
  | .const _ => 0
  | .var _   => 0
  | .not g   => g.mulDepth
  | .and a b => Nat.max a.mulDepth b.mulDepth + 1
  | .xor a b => Nat.max a.mulDepth b.mulDepth

def Gate.andCount {n : Nat} : Gate n → Nat
  | .const _ => 0
  | .var _   => 0
  | .not g   => g.andCount
  | .and a b => a.andCount + b.andCount + 1
  | .xor a b => a.andCount + b.andCount

def simplifyNot {n : Nat} : Gate n → Gate n
  | .const b => .const (!b)
  | .not g   => g
  | g        => .not g

def balanceAnd {n : Nat} : Gate n → Gate n → Gate n
  | .and a1 a2, b =>
    if b.mulDepth < a1.mulDepth then
      .and a1 (.and a2 b)
    else
      .and (.and a1 a2) b
  | a, .and b1 b2 =>
    if a.mulDepth < b2.mulDepth then
      .and (.and a b1) b2
    else
      .and a (.and b1 b2)
  | a, b => .and a b

def simplifyAnd {n : Nat} : Gate n → Gate n → Gate n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, g  => g
  | g, .const true  => g
  | a, b            => balanceAnd a b

def simplifyXor {n : Nat} : Gate n → Gate n → Gate n
  | .const false, g => g
  | g, .const false => g
  | .const true, g  => simplifyNot g
  | g, .const true  => simplifyNot g
  | .and a b, .and c d =>
    if a == c then .and a (.xor b d)
    else if a == d then .and a (.xor b c)
    else if b == c then .and b (.xor a d)
    else if b == d then .and b (.xor a c)
    else .xor (.and a b) (.and c d)
  | a, b => .xor a b

def optimizeStep {n : Nat} : Gate n → Gate n
  | .const b => .const b
  | .var i   => .var i
  | .not g   => simplifyNot (optimizeStep g)
  | .and a b => simplifyAnd (optimizeStep a) (optimizeStep b)
  | .xor a b => simplifyXor (optimizeStep a) (optimizeStep b)

def optimizeIter {n : Nat} : Nat → Gate n → Gate n
  | 0, g     => g
  | k + 1, g =>
    let g' := optimizeStep g
    if g' == g then g else optimizeIter k g'

def optimize {n : Nat} (g : Gate n) : Gate n :=
  optimizeIter (g.andCount + 2) g

theorem simplifyNot_sound {n : Nat} (g : Gate n) (x : Env n) :
    (simplifyNot g).eval x = !(g.eval x) := by
  cases g <;> simp [simplifyNot, Gate.eval]

theorem balanceAnd_sound {n : Nat} (a b : Gate n) (x : Env n) :
    (balanceAnd a b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | and a1 a2 =>
    simp only [balanceAnd]
    split
    · simp [Gate.eval, Bool.and_assoc]
    · rfl

  | const _ | var _ | not _ | xor _ _ =>
    cases b with
    | and b1 b2 =>
      simp only [balanceAnd]
      split
      · simp [Gate.eval, Bool.and_assoc]
      · rfl
    | _ => rfl

theorem simplifyAnd_sound {n : Nat} (a b : Gate n) (x : Env n) :
    (simplifyAnd a b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | const v => cases v <;> cases b with
    | const w => cases w <;> simp [simplifyAnd, Gate.eval]
    | _ => simp [simplifyAnd, Gate.eval]

  | var _ | not _ | and _ _ | xor _ _ =>
    cases b with
    | const v => cases v <;> simp [simplifyAnd, Gate.eval]
    | _ => simp [simplifyAnd, balanceAnd_sound, Gate.eval]

theorem simplifyXor_sound {n : Nat} (a b : Gate n) (x : Env n) :
    (simplifyXor a b).eval x = bne (a.eval x) (b.eval x) := by
  cases a with
  | const v =>
    cases v <;> cases b with
    | const w => cases w <;> simp [simplifyXor, simplifyNot_sound, Gate.eval]
    | _ => simp [simplifyXor, simplifyNot_sound, Gate.eval]

  | var _ | not _ | xor _ _ =>
    cases b with
    | const v => cases v <;> simp [simplifyXor, simplifyNot_sound, Gate.eval]
    | _ => simp [simplifyXor, Gate.eval]
  | and a1 a2 =>
    cases b with
    | const v => cases v <;> simp [simplifyXor, simplifyNot_sound, Gate.eval]
    | and b1 b2 =>
      simp only [simplifyXor]
      split
      · next h =>
        have ha : a1 = b1 := eq_of_beq h
        subst ha; simp only [Gate.eval]
        cases a1.eval x <;> cases a2.eval x <;> cases b2.eval x <;> rfl
      · split
        · next h =>
          have ha : a1 = b2 := eq_of_beq h
          subst ha; simp only [Gate.eval]
          cases a1.eval x <;> cases a2.eval x <;> cases b1.eval x <;> rfl
        · split
          · next h =>
            have hb : a2 = b1 := eq_of_beq h
            subst hb; simp only [Gate.eval]
            cases a2.eval x <;> cases a1.eval x <;> cases b2.eval x <;> rfl
          · split
            · next h =>
              have hb : a2 = b2 := eq_of_beq h
              subst hb; simp only [Gate.eval]
              cases a2.eval x <;> cases a1.eval x <;> cases b1.eval x <;> rfl
            · rfl
    | _ => simp [simplifyXor, Gate.eval]

theorem optimizeStep_sound {n : Nat} (g : Gate n) (x : Env n) :
    (optimizeStep g).eval x = g.eval x := by
  induction g with
  | const _ => rfl
  | var _ => rfl
  | not g ih =>
    simp only [optimizeStep, Gate.eval]
    rw [simplifyNot_sound, ih]
  | and a b iha ihb =>
    simp only [optimizeStep, Gate.eval]
    rw [simplifyAnd_sound, iha, ihb]
  | xor a b iha ihb =>
    simp only [optimizeStep, Gate.eval]
    rw [simplifyXor_sound, iha, ihb]

theorem optimizeIter_sound {n : Nat} (k : Nat) (g : Gate n) (x : Env n) :
    (optimizeIter k g).eval x = g.eval x := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [optimizeIter]
    split
    · rfl
    · rw [ih, optimizeStep_sound]

theorem optimize_sound {n : Nat} (g : Gate n) (x : Env n) :
    (optimize g).eval x = g.eval x :=
  optimizeIter_sound _ g x

#print axioms optimize_sound

end PrivateCircuitOptimizer
