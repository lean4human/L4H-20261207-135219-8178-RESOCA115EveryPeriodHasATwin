import Mathlib.Data.Int.Basic
import Window51Steps1
import Window51Steps2
import Window51Steps3
import Window51Steps4
import Window51Steps5
import Window51Steps6
import Window51Steps7
import Window51Steps8

private theorem ruleClauses (p q a b c : Bool)
    (h : Bool.xor p q = (!b || (a && !c))) :
    ((b = true) ∨ (p = true) ∨ (q = true)) ∧
    ((b = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) ∧
    ((c = true) ∨ (p = true) ∨ (q = true) ∨ ¬ (a = true)) ∧
    ((a = true) ∨ (p = true) ∨ ¬ (b = true) ∨ ¬ (q = true)) ∧
    ((a = true) ∨ (q = true) ∨ ¬ (b = true) ∨ ¬ (p = true)) ∧
    ((c = true) ∨ ¬ (a = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) ∧
    ((p = true) ∨ ¬ (b = true) ∨ ¬ (c = true) ∨ ¬ (q = true)) ∧
    ((q = true) ∨ ¬ (b = true) ∨ ¬ (c = true) ∨ ¬ (p = true)) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases c <;> simp_all

private theorem endClauses (p b q : Bool)
    (h : b || Bool.xor p q = true) :
    ((b = true) ∨ (p = true) ∨ (q = true)) ∧
    ((b = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) := by
  cases p <;> cases b <;> cases q <;> simp_all

private theorem differenceClauses (p q : Bool) (h : p ≠ q) :
    ((p = true) ∨ (q = true)) ∧ (¬ (p = true) ∨ ¬ (q = true)) := by
  cases p <;> cases q <;> simp_all

def variableIndex51 (column : ℕ) (t : ℤ) : ℕ :=
  1 + column * 51 + (t % (if column ≥ 6 then 3 else 51)).toNat

theorem windowContradiction51 (z : ℕ → Bool)
    (ha : ∀ t : ℤ, z (variableIndex51 0 t) ||
      Bool.xor (z (variableIndex51 0 (t - 1))) (z (variableIndex51 0 (t + 1))) = true)
    (hf : ∀ t : ℤ, z (variableIndex51 7 t) ||
      Bool.xor (z (variableIndex51 7 (t - 1))) (z (variableIndex51 7 (t + 1))) = true)
    (step1 : ∀ t : ℤ, Bool.xor (z (variableIndex51 1 (t - 1)))
      (z (variableIndex51 1 (t + 1))) =
      (!(z (variableIndex51 1 t)) ||
        (z (variableIndex51 0 t) && !(z (variableIndex51 2 t)))))
    (step2 : ∀ t : ℤ, Bool.xor (z (variableIndex51 2 (t - 1)))
      (z (variableIndex51 2 (t + 1))) =
      (!(z (variableIndex51 2 t)) ||
        (z (variableIndex51 1 t) && !(z (variableIndex51 3 t)))))
    (step3 : ∀ t : ℤ, Bool.xor (z (variableIndex51 3 (t - 1)))
      (z (variableIndex51 3 (t + 1))) =
      (!(z (variableIndex51 3 t)) ||
        (z (variableIndex51 2 t) && !(z (variableIndex51 4 t)))))
    (step4 : ∀ t : ℤ, Bool.xor (z (variableIndex51 4 (t - 1)))
      (z (variableIndex51 4 (t + 1))) =
      (!(z (variableIndex51 4 t)) ||
        (z (variableIndex51 3 t) && !(z (variableIndex51 5 t)))))
    (step5 : ∀ t : ℤ, Bool.xor (z (variableIndex51 5 (t - 1)))
      (z (variableIndex51 5 (t + 1))) =
      (!(z (variableIndex51 5 t)) ||
        (z (variableIndex51 4 t) && !(z (variableIndex51 6 t)))))
    (step6 : ∀ t : ℤ, Bool.xor (z (variableIndex51 6 (t - 1)))
      (z (variableIndex51 6 (t + 1))) =
      (!(z (variableIndex51 6 t)) ||
        (z (variableIndex51 5 t) && !(z (variableIndex51 7 t)))))
    (different : z 256 ≠ z 259) : False := by
  have c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true) := (ruleClauses _ _ _ _ _ (step1 0)).1
  have c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.1
  have c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.1
  have c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.2
  have c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true) := (ruleClauses _ _ _ _ _ (step2 0)).1
  have c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.1
  have c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.2.1
  have c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.2.2
  have c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 0)).1
  have c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.1
  have c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.1
  have c25 : (z 103 = true) ∨ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.1
  have c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.1
  have c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.1
  have c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.2
  have c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 0)).1
  have c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.1
  have c31 : (z 256 = true) ∨ (z 255 = true) ∨ (z 206 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.1
  have c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.1
  have c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.1
  have c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.2.1
  have c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.2.2
  have c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 0)).1
  have c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.1
  have c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.1
  have c40 : (z 205 = true) ∨ (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.1
  have c41 : (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.1
  have c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.1
  have c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.2.1
  have c44 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.2.2
  have c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true) := (ruleClauses _ _ _ _ _ (step6 0)).1
  have c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step6 0)).2.1
  have c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true) := (ruleClauses _ _ _ _ _ (step1 1)).1
  have c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.1
  have c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.1
  have c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.2
  have c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true) := (ruleClauses _ _ _ _ _ (step2 1)).1
  have c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.1
  have c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.1
  have c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.2
  have c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 1)).1
  have c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.1
  have c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.1
  have c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.2
  have c81 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 1)).1
  have c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.1
  have c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.1
  have c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.1
  have c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.2.1
  have c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.2.2
  have c89 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 1)).1
  have c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.1
  have c91 : (z 308 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.1
  have c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.1
  have c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.1
  have c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.1
  have c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.2.1
  have c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.2.2
  have c97 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true) := (ruleClauses _ _ _ _ _ (step6 1)).1
  have c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step6 1)).2.1
  have c101 : (z 257 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step6 1)).2.2.2.2.1
  have c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true) := (ruleClauses _ _ _ _ _ (step1 2)).1
  have c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.1
  have c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.1
  have c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.2
  have c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 2)).1
  have c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.1
  have c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.1
  have c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.2
  have c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 2)).1
  have c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.1
  have c130 : (z 207 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.1
  have c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.1
  have c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.2
  have c133 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 2)).1
  have c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.1
  have c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.1
  have c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.1
  have c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.2.1
  have c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.2.2
  have c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 2)).1
  have c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.1
  have c143 : (z 309 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.1
  have c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.1
  have c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.1
  have c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.1
  have c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.2.1
  have c148 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.2.2
  have c150 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step6 2)).2.1
  have c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true) := (ruleClauses _ _ _ _ _ (step1 3)).1
  have c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.1
  have c165 : (z 54 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.1
  have c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.2
  have c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 3)).1
  have c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.1
  have c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.1
  have c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.2
  have c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 3)).1
  have c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.1
  have c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.1
  have c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.1
  have c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.1
  have c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.2
  have c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 3)).1
  have c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.1
  have c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.1
  have c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.1
  have c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.1
  have c190 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.2
  have c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 3)).1
  have c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.1
  have c193 : (z 307 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.1
  have c194 : (z 208 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.1
  have c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.1
  have c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.2.1
  have c197 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.2.2.1
  have c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.2.2.2
  have c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true) := (ruleClauses _ _ _ _ _ (step1 4)).1
  have c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.1
  have c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.1
  have c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.2
  have c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 4)).1
  have c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.1
  have c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.1
  have c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.1
  have c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.1
  have c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.2
  have c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 4)).1
  have c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.1
  have c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.1
  have c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.1
  have c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.1
  have c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.2
  have c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 4)).1
  have c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.1
  have c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.1
  have c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.1
  have c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.1
  have c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.2
  have c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 4)).1
  have c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.1
  have c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.1
  have c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.1
  have c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.1
  have c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.2.1
  have c247 : (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.2.2.1
  have c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.2.2.2
  have c253 : (z 260 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step6 4)).2.2.2.2.1
  have c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 5)).1
  have c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.1
  have c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.1
  have c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.2
  have c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 5)).1
  have c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.1
  have c271 : (z 57 = true) ∨ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.1
  have c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.1
  have c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.2.1
  have c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.2.2
  have c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 5)).1
  have c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.1
  have c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.1
  have c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.1
  have c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.1
  have c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.2
  have c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 5)).1
  have c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.1
  have c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.1
  have c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.1
  have c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.1
  have c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.1
  have c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.1
  have c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.2
  have c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 5)).1
  have c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.1
  have c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.1
  have c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.1
  have c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.1
  have c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.1
  have c297 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.2.1
  have c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.2.2
  have c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 6)).1
  have c310 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.1
  have c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.1
  have c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.2
  have c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 6)).1
  have c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.1
  have c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.1
  have c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.1
  have c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.1
  have c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.2
  have c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 6)).1
  have c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.1
  have c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.1
  have c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.1
  have c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.1
  have c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.1
  have c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.2.1
  have c332 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.2.2
  have c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 6)).1
  have c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.1
  have c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.1
  have c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.1
  have c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.1
  have c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.1
  have c339 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.2.1
  have c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.2.2
  have c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 6)).1
  have c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.1
  have c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.1
  have c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.1
  have c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.1
  have c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.1
  have c347 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.2.1
  have c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.2.2
  have c353 : (z 262 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step6 6)).2.2.2.2.1
  have c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 7)).1
  have c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.1
  have c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.1
  have c366 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.2
  have c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 7)).1
  have c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.1
  have c369 : (z 161 = true) ∨ (z 109 = true) ∨ (z 111 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.1
  have c370 : (z 59 = true) ∨ (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.1
  have c371 : (z 59 = true) ∨ (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.1
  have c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.1
  have c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.2.1
  have c374 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.2.2
  have c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 7)).1
  have c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.1
  have c377 : (z 212 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.1
  have c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.1
  have c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.1
  have c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.1
  have c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.2.1
  have c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.2.2
  have c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 7)).1
  have c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.1
  have c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.1
  have c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.1
  have c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.1
  have c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.1
  have c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.2.1
  have c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.2.2
  have c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 7)).1
  have c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.1
  have c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.1
  have c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.1
  have c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.1
  have c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.2.1
  have c397 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.2.2.1
  have c398 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.2.2.2
  have c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 8)).1
  have c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.1
  have c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.1
  have c416 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.2
  have c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 8)).1
  have c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.1
  have c419 : (z 162 = true) ∨ (z 110 = true) ∨ (z 112 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.1
  have c420 : (z 60 = true) ∨ (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.1
  have c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.1
  have c422 : (z 162 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.1
  have c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.2.1
  have c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.2.2
  have c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 8)).1
  have c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.1
  have c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.1
  have c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.1
  have c429 : (z 111 = true) ∨ (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.1
  have c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.1
  have c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.1
  have c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.2
  have c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 8)).1
  have c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.1
  have c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.1
  have c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.1
  have c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.1
  have c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.1
  have c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.2.1
  have c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.2.2
  have c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 8)).1
  have c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.1
  have c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.1
  have c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.1
  have c445 : (z 213 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.1
  have c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.1
  have c447 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.2.1
  have c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.2.2
  have c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 9)).1
  have c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.1
  have c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.1
  have c466 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.2
  have c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 9)).1
  have c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.1
  have c469 : (z 163 = true) ∨ (z 111 = true) ∨ (z 113 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.1
  have c470 : (z 61 = true) ∨ (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.1
  have c471 : (z 61 = true) ∨ (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.1
  have c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.1
  have c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.1
  have c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.2
  have c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 9)).1
  have c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.1
  have c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.1
  have c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.1
  have c479 : (z 112 = true) ∨ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.1
  have c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.1
  have c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.2.1
  have c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.2.2
  have c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 9)).1
  have c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.1
  have c485 : (z 265 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.1
  have c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.1
  have c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.1
  have c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.1
  have c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.2.1
  have c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.2.2
  have c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 9)).1
  have c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.1
  have c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.1
  have c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.1
  have c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.1
  have c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.2.1
  have c497 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.2.2.1
  have c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.2.2.2
  have c502 : (z 265 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step6 9)).2.2.2.1
  have c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 10)).1
  have c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.1
  have c515 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.1
  have c516 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.2
  have c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 10)).1
  have c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.1
  have c519 : (z 164 = true) ∨ (z 112 = true) ∨ (z 114 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.1
  have c520 : (z 62 = true) ∨ (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.1
  have c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.1
  have c522 : (z 164 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.1
  have c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.1
  have c524 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.2
  have c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 10)).1
  have c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.1
  have c527 : (z 215 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.1
  have c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.1
  have c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.1
  have c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.1
  have c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.2.1
  have c532 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.2.2
  have c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 10)).1
  have c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.1
  have c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.1
  have c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.1
  have c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.1
  have c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.1
  have c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.2.1
  have c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.2.2
  have c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 10)).1
  have c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.1
  have c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.1
  have c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.1
  have c545 : (z 215 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.1
  have c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.2.1
  have c547 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.2.2.1
  have c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.2.2.2
  have c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 11)).1
  have c560 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.1
  have c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.1
  have c566 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.2
  have c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 11)).1
  have c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.1
  have c569 : (z 165 = true) ∨ (z 113 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.1
  have c570 : (z 63 = true) ∨ (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.1
  have c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.1
  have c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.1
  have c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.2.1
  have c574 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.2.2
  have c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 11)).1
  have c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.1
  have c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.1
  have c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.1
  have c579 : (z 114 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.1
  have c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.1
  have c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.2.1
  have c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.2.2
  have c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 11)).1
  have c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.1
  have c585 : (z 267 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.1
  have c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.1
  have c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.1
  have c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.1
  have c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.2.1
  have c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.2.2
  have c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 11)).1
  have c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.1
  have c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.1
  have c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.1
  have c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.1
  have c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.1
  have c597 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.2.1
  have c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.2.2
  have c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 12)).1
  have c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.1
  have c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.2.2.2.2.2.1
  have c616 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.2.2.2.2.2.2
  have c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 12)).1
  have c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.1
  have c619 : (z 166 = true) ∨ (z 114 = true) ∨ (z 116 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.1
  have c620 : (z 64 = true) ∨ (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.1
  have c621 : (z 64 = true) ∨ (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.1
  have c622 : (z 166 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.1
  have c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.1
  have c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.2
  have c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 12)).1
  have c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.1
  have c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.1
  have c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.1
  have c629 : (z 115 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.1
  have c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.1
  have c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.2.1
  have c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.2.2
  have c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 12)).1
  have c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.1
  have c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.1
  have c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.1
  have c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.1
  have c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.1
  have c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.2.1
  have c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.2.2
  have c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 12)).1
  have c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.1
  have c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.1
  have c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.1
  have c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.1
  have c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.1
  have c647 : (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.2.1
  have c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.2.2
  have c652 : (z 268 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step6 12)).2.2.2.1
  have c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 13)).1
  have c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.1
  have c665 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.2.2.2.2.2.1
  have c666 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.2.2.2.2.2.2
  have c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 13)).1
  have c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.1
  have c669 : (z 167 = true) ∨ (z 115 = true) ∨ (z 117 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.1
  have c670 : (z 65 = true) ∨ (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.1
  have c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.1
  have c672 : (z 167 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.1
  have c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.1
  have c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.2
  have c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 13)).1
  have c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.1
  have c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.1
  have c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.1
  have c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.1
  have c680 : (z 218 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.1
  have c681 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.2.1
  have c682 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.2.2
  have c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 13)).1
  have c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.1
  have c685 : (z 269 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.1
  have c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.1
  have c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.1
  have c688 : (z 269 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.1
  have c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.2.1
  have c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.2.2
  have c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 13)).1
  have c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.1
  have c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.1
  have c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.1
  have c695 : (z 218 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.1
  have c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.2.1
  have c698 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.2.2.2
  have c702 : (z 269 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step6 13)).2.2.2.1
  have c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 14)).1
  have c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.1
  have c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.1
  have c716 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.2
  have c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 14)).1
  have c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.1
  have c719 : (z 168 = true) ∨ (z 116 = true) ∨ (z 118 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.1
  have c720 : (z 66 = true) ∨ (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.1
  have c721 : (z 66 = true) ∨ (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.1
  have c722 : (z 168 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.1
  have c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.2.1
  have c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.2.2
  have c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 14)).1
  have c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.1
  have c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.1
  have c728 : (z 117 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.1
  have c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.1
  have c730 : (z 219 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.1
  have c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.2.1
  have c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.2.2
  have c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 14)).1
  have c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.1
  have c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.1
  have c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.1
  have c737 : (z 168 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.1
  have c738 : (z 270 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.1
  have c739 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.2.1
  have c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.2.2
  have c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 14)).1
  have c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.1
  have c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.1
  have c744 : (z 219 = true) ∨ (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.1
  have c745 : (z 219 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.1
  have c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.1
  have c747 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.2.1
  have c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.2.2
  have c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 15)).1
  have c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.1
  have c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.1
  have c766 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.2
  have c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 15)).1
  have c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.1
  have c769 : (z 169 = true) ∨ (z 117 = true) ∨ (z 119 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.1
  have c771 : (z 67 = true) ∨ (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.1
  have c772 : (z 169 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.1
  have c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.1
  have c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.2
  have c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 15)).1
  have c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.1
  have c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.1
  have c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.1
  have c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.1
  have c780 : (z 220 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.1
  have c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.2.1
  have c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.2.2
  have c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 15)).1
  have c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.1
  have c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.1
  have c786 : (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.1
  have c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.1
  have c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.2.1
  have c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.2.2.2
  have c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 15)).1
  have c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.1
  have c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.1
  have c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.1
  have c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.1
  have c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.2.1
  have c798 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.2.2.2
  have c802 : (z 271 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step6 15)).2.2.2.1
  have c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 16)).1
  have c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.1
  have c815 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.1
  have c816 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.2
  have c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 16)).1
  have c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.1
  have c819 : (z 170 = true) ∨ (z 118 = true) ∨ (z 120 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.1
  have c820 : (z 68 = true) ∨ (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.1
  have c821 : (z 68 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.1
  have c822 : (z 170 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.1
  have c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.1
  have c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.2
  have c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 16)).1
  have c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.1
  have c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.1
  have c828 : (z 119 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.1
  have c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.1
  have c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.1
  have c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.2.1
  have c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.2.2
  have c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 16)).1
  have c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.1
  have c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.1
  have c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.1
  have c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.1
  have c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.1
  have c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.2.1
  have c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.2.2
  have c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 16)).1
  have c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.1
  have c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.1
  have c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.1
  have c845 : (z 221 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.1
  have c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.2.1
  have c848 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.2.2.2
  have c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 17)).1
  have c860 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.1
  have c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.1
  have c866 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.2
  have c867 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 17)).1
  have c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.1
  have c869 : (z 171 = true) ∨ (z 119 = true) ∨ (z 121 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.1
  have c870 : (z 69 = true) ∨ (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.1
  have c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.1
  have c872 : (z 171 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.1
  have c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.2.1
  have c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.2.2
  have c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 17)).1
  have c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.1
  have c877 : (z 222 = true) ∨ (z 170 = true) ∨ (z 172 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.1
  have c878 : (z 120 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.1
  have c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.1
  have c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.1
  have c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.2.1
  have c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.2.2
  have c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 17)).1
  have c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.1
  have c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.1
  have c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.1
  have c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.1
  have c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.1
  have c889 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.2.1
  have c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.2.2
  have c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 17)).1
  have c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.1
  have c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.1
  have c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.1
  have c895 : (z 222 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.1
  have c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.2.1
  have c898 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.2.2.2
  have c909 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 18)).1
  have c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 18)).2.1
  have c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 18)).2.2.2.2.2.2.1
  have c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 18)).1
  have c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.1
  have c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.1
  have c922 : (z 172 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.1
  have c923 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.2.1
  have c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.2.2
  have c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 18)).1
  have c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.1
  have c927 : (z 223 = true) ∨ (z 171 = true) ∨ (z 173 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.1
  have c928 : (z 121 = true) ∨ (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.1
  have c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.1
  have c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.1
  have c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.2.1
  have c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.2.2
  have c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 18)).1
  have c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.1
  have c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.1
  have c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.1
  have c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.1
  have c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.1
  have c939 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.2.1
  have c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.2.2
  have c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 18)).1
  have c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.1
  have c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.1
  have c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.1
  have c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.1
  have c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.2.1
  have c947 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.2.2.1
  have c948 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.2.2.2
  have c959 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 19)).1
  have c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.1
  have c965 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.2.2.2.2.2.1
  have c966 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.2.2.2.2.2.2
  have c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 19)).1
  have c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.1
  have c971 : (z 71 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.1
  have c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.2.2.1
  have c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.2.2.2
  have c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 19)).1
  have c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.1
  have c977 : (z 224 = true) ∨ (z 172 = true) ∨ (z 174 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.1
  have c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.1
  have c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.1
  have c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.1
  have c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.2.1
  have c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.2.2
  have c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 19)).1
  have c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.1
  have c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.1
  have c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.1
  have c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.1
  have c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.1
  have c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.2.1
  have c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.2.2
  have c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 19)).1
  have c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.1
  have c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.1
  have c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.1
  have c995 : (z 224 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.1
  have c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.2.1
  have c998 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.2.2.2
  have c1009 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 20)).1
  have c1010 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 20)).2.1
  have c1015 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 20)).2.2.2.2.2.2.1
  have c1016 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 20)).2.2.2.2.2.2.2
  have c1017 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 20)).1
  have c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.1
  have c1020 : (z 72 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.1
  have c1021 : (z 72 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.1
  have c1022 : (z 174 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.1
  have c1023 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.2.1
  have c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.2.2
  have c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 20)).1
  have c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.1
  have c1027 : (z 225 = true) ∨ (z 173 = true) ∨ (z 175 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.1
  have c1028 : (z 123 = true) ∨ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.1
  have c1029 : (z 123 = true) ∨ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.1
  have c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.1
  have c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.2.1
  have c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.2.2
  have c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 20)).1
  have c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.1
  have c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.1
  have c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.1
  have c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.1
  have c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.1
  have c1039 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.2.1
  have c1040 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.2.2
  have c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 20)).1
  have c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.1
  have c1043 : (z 309 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.1
  have c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.1
  have c1045 : (z 225 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.1
  have c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.2.1
  have c1047 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.2.2.1
  have c1048 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.2.2.2
  have c1059 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 21)).1
  have c1060 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 21)).2.1
  have c1065 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 21)).2.2.2.2.2.2.1
  have c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 21)).1
  have c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.1
  have c1069 : (z 175 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.1
  have c1071 : (z 73 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.1
  have c1072 : (z 175 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.1
  have c1073 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.2.1
  have c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.2.2
  have c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 21)).1
  have c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.1
  have c1077 : (z 226 = true) ∨ (z 174 = true) ∨ (z 176 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.1
  have c1078 : (z 124 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.1
  have c1079 : (z 124 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.1
  have c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.1
  have c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.2.1
  have c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.2.2
  have c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 21)).1
  have c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.1
  have c1085 : (z 277 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.1
  have c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.1
  have c1087 : (z 175 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.1
  have c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.1
  have c1089 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.2.1
  have c1090 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.2.2
  have c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 21)).1
  have c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.1
  have c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.1
  have c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.1
  have c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.2.1
  have c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.2.2.1
  have c1109 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 22)).1
  have c1110 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 22)).2.1
  have c1115 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 22)).2.2.2.2.2.2.1
  have c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 22)).1
  have c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.1
  have c1121 : (z 74 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.1
  have c1122 : (z 176 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.1
  have c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.2.1
  have c1124 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.2.2
  have c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 22)).1
  have c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.1
  have c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.1
  have c1128 : (z 125 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.1
  have c1129 : (z 125 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.1
  have c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.1
  have c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.2.1
  have c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.2.2
  have c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 22)).1
  have c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.1
  have c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.1
  have c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.1
  have c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.1
  have c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.1
  have c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.2.1
  have c1140 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.2.2
  have c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 22)).1
  have c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.1
  have c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.1
  have c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.1
  have c1145 : (z 227 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.2.1
  have c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.2.2.1
  have c1159 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 23)).1
  have c1160 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 23)).2.1
  have c1165 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 23)).2.2.2.2.2.2.1
  have c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 23)).1
  have c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.1
  have c1169 : (z 177 = true) ∨ (z 125 = true) ∨ (z 127 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.1
  have c1171 : (z 75 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.1
  have c1172 : (z 177 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.2.1
  have c1173 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.2.2.1
  have c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 23)).1
  have c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.1
  have c1177 : (z 228 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.1
  have c1178 : (z 126 = true) ∨ (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.1
  have c1179 : (z 126 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.1
  have c1180 : (z 228 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.1
  have c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.2.1
  have c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.2.2
  have c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 23)).1
  have c1184 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.1
  have c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.1
  have c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.1
  have c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.1
  have c1188 : (z 279 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.1
  have c1189 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.2.1
  have c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.2.2
  have c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 23)).1
  have c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.1
  have c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.1
  have c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.1
  have c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.1
  have c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.2.1
  have c1198 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.2.2.2
  have c1209 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 24)).1
  have c1210 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 24)).2.1
  have c1215 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 24)).2.2.2.2.2.2.1
  have c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 24)).1
  have c1218 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.1
  have c1219 : (z 178 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.1
  have c1220 : (z 76 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.1
  have c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.2.2.1
  have c1224 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.2.2.2
  have c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 24)).1
  have c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.1
  have c1227 : (z 229 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.1
  have c1228 : (z 127 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.1
  have c1229 : (z 127 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.1
  have c1230 : (z 229 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.1
  have c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.2.1
  have c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.2.2
  have c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 24)).1
  have c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.1
  have c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.1
  have c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.1
  have c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.1
  have c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.1
  have c1239 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.2.1
  have c1240 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.2.2
  have c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 24)).1
  have c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.1
  have c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.1
  have c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.1
  have c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.1
  have c1246 : (z 307 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.2.1
  have c1248 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.2.2.2
  have c1259 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 25)).1
  have c1260 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 25)).2.1
  have c1265 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 25)).2.2.2.2.2.2.1
  have c1267 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 25)).1
  have c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.1
  have c1269 : (z 179 = true) ∨ (z 127 = true) ∨ (z 129 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.1
  have c1271 : (z 77 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.1
  have c1272 : (z 179 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.1
  have c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.2.1
  have c1274 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.2.2
  have c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 25)).1
  have c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.1
  have c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.1
  have c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.1
  have c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.1
  have c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.2.1
  have c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.2.2
  have c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 25)).1
  have c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.1
  have c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.1
  have c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.1
  have c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.1
  have c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.1
  have c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.2.1
  have c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.2.2
  have c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 25)).1
  have c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.1
  have c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.1
  have c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.1
  have c1295 : (z 230 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.1
  have c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.2.1
  have c1297 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.2.2.1
  have c1310 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 26)).2.1
  have c1315 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 26)).2.2.2.2.2.2.1
  have c1316 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 26)).2.2.2.2.2.2.2
  have c1317 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 26)).1
  have c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.1
  have c1319 : (z 180 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.1
  have c1320 : (z 78 = true) ∨ (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.1
  have c1321 : (z 78 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.1
  have c1322 : (z 180 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.2.1
  have c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.2.2.1
  have c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 26)).1
  have c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.1
  have c1327 : (z 231 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.1
  have c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.1
  have c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.1
  have c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.2.1
  have c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.2.2
  have c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 26)).1
  have c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.1
  have c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.1
  have c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.1
  have c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.1
  have c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.1
  have c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.2.1
  have c1340 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.2.2
  have c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 26)).1
  have c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.1
  have c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.1
  have c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.1
  have c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.1
  have c1346 : (z 309 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.2.1
  have c1348 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.2.2.2
  have c1359 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 27)).1
  have c1360 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.1
  have c1365 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.2.2.2.2.2.1
  have c1366 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.2.2.2.2.2.2
  have c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 27)).1
  have c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.1
  have c1369 : (z 181 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.1
  have c1370 : (z 79 = true) ∨ (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.1
  have c1372 : (z 181 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.1
  have c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.2.1
  have c1374 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.2.2
  have c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 27)).1
  have c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.1
  have c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.1
  have c1378 : (z 130 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.1
  have c1379 : (z 130 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.1
  have c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.1
  have c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.2.1
  have c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.2.2
  have c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 27)).1
  have c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.1
  have c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.1
  have c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.1
  have c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.1
  have c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.1
  have c1389 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.2.1
  have c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.2.2
  have c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 27)).1
  have c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.1
  have c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.1
  have c1394 : (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.1
  have c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.1
  have c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.2.1
  have c1397 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.2.2.1
  have c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.2.2.2
  have c1409 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 28)).1
  have c1410 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 28)).2.1
  have c1415 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 28)).2.2.2.2.2.2.1
  have c1416 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 28)).2.2.2.2.2.2.2
  have c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 28)).1
  have c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.1
  have c1419 : (z 182 = true) ∨ (z 130 = true) ∨ (z 132 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.1
  have c1420 : (z 80 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.1
  have c1422 : (z 182 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.2.1
  have c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.2.2.1
  have c1424 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.2.2.2
  have c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 28)).1
  have c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.1
  have c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.1
  have c1428 : (z 131 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.1
  have c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.1
  have c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.1
  have c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.2.1
  have c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.2.2
  have c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 28)).1
  have c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.1
  have c1435 : (z 284 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.1
  have c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.1
  have c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.1
  have c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.1
  have c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.2.1
  have c1440 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.2.2
  have c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 28)).1
  have c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.1
  have c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.1
  have c1444 : (z 233 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.1
  have c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.1
  have c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.2.1
  have c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.2.2.1
  have c1459 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 29)).1
  have c1460 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 29)).2.1
  have c1465 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 29)).2.2.2.2.2.2.1
  have c1466 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 29)).2.2.2.2.2.2.2
  have c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 29)).1
  have c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.1
  have c1469 : (z 183 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.1
  have c1470 : (z 81 = true) ∨ (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.1
  have c1471 : (z 81 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.1
  have c1472 : (z 183 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.1
  have c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.2.1
  have c1474 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.2.2
  have c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 29)).1
  have c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.1
  have c1477 : (z 234 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.1
  have c1478 : (z 132 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.1
  have c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.1
  have c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.1
  have c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.2.1
  have c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.2.2
  have c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 29)).1
  have c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.1
  have c1485 : (z 285 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.1
  have c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.1
  have c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.1
  have c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.1
  have c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.2.1
  have c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.2.2
  have c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 29)).1
  have c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.1
  have c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.1
  have c1494 : (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.1
  have c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.1
  have c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.1
  have c1497 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.2.1
  have c1498 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.2.2
  have c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 30)).1
  have c1510 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.1
  have c1515 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.2.2.2.2.2.1
  have c1516 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.2.2.2.2.2.2
  have c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 30)).1
  have c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.1
  have c1519 : (z 184 = true) ∨ (z 132 = true) ∨ (z 134 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.1
  have c1520 : (z 82 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.1
  have c1522 : (z 184 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.1
  have c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.2.1
  have c1524 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.2.2
  have c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 30)).1
  have c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.1
  have c1527 : (z 235 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.1
  have c1528 : (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.1
  have c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.1
  have c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.1
  have c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.2.1
  have c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.2.2
  have c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 30)).1
  have c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.1
  have c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.1
  have c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.1
  have c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.1
  have c1538 : (z 286 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.1
  have c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.2.1
  have c1540 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.2.2
  have c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 30)).1
  have c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.1
  have c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.1
  have c1544 : (z 235 = true) ∨ (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.1
  have c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.1
  have c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.2.1
  have c1547 : (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.2.2.1
  have c1548 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.2.2.2
  have c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 31)).1
  have c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 31)).2.1
  have c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 31)).2.2.2.2.2.2.2
  have c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 31)).1
  have c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.1
  have c1569 : (z 185 = true) ∨ (z 133 = true) ∨ (z 135 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.1
  have c1570 : (z 83 = true) ∨ (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.1
  have c1572 : (z 185 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.2.1
  have c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.2.2.1
  have c1574 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.2.2.2
  have c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 31)).1
  have c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.1
  have c1577 : (z 236 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.1
  have c1578 : (z 134 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.1
  have c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.1
  have c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.1
  have c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.2.1
  have c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.2.2
  have c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 31)).1
  have c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.1
  have c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.1
  have c1586 : (z 185 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.1
  have c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.1
  have c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.1
  have c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.2.1
  have c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.2.2
  have c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 31)).1
  have c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.1
  have c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.1
  have c1594 : (z 236 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.1
  have c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.1
  have c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.2.1
  have c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.2.2.1
  have c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 32)).1
  have c1610 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.1
  have c1615 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.2.2.2.2.2.1
  have c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.2.2.2.2.2.2
  have c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 32)).1
  have c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.1
  have c1619 : (z 186 = true) ∨ (z 134 = true) ∨ (z 136 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.1
  have c1620 : (z 84 = true) ∨ (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.1
  have c1621 : (z 84 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.1
  have c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.2.1
  have c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.2.2.1
  have c1624 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.2.2.2
  have c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 32)).1
  have c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.1
  have c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.1
  have c1628 : (z 135 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.1
  have c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.1
  have c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.1
  have c1631 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.2.1
  have c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.2.2
  have c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 32)).1
  have c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.1
  have c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.1
  have c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.1
  have c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.1
  have c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.1
  have c1639 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.2.1
  have c1640 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.2.2
  have c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 32)).1
  have c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.1
  have c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.1
  have c1644 : (z 237 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.1
  have c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.1
  have c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.2.1
  have c1648 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.2.2.2
  have c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 33)).1
  have c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.1
  have c1665 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.2.2.2.2.2.1
  have c1666 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.2.2.2.2.2.2
  have c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 33)).1
  have c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.1
  have c1669 : (z 187 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.1
  have c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.1
  have c1671 : (z 85 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.1
  have c1672 : (z 187 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.1
  have c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.2.1
  have c1674 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.2.2
  have c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 33)).1
  have c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.1
  have c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.1
  have c1678 : (z 136 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.1
  have c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.1
  have c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.1
  have c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.2.1
  have c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.2.2
  have c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 33)).1
  have c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.1
  have c1685 : (z 289 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.1
  have c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.1
  have c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.1
  have c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.1
  have c1689 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.2.1
  have c1690 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.2.2
  have c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 33)).1
  have c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.1
  have c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.1
  have c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.1
  have c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.2.1
  have c1697 : (z 288 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.2.2.1
  have c1698 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.2.2.2
  have c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 34)).1
  have c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 34)).2.1
  have c1715 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 34)).2.2.2.2.2.2.1
  have c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 34)).2.2.2.2.2.2.2
  have c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 34)).1
  have c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.1
  have c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.1
  have c1721 : (z 86 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.1
  have c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.1
  have c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.2.1
  have c1724 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.2.2
  have c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 34)).1
  have c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.1
  have c1727 : (z 239 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.1
  have c1728 : (z 137 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.1
  have c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.1
  have c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.1
  have c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.2.1
  have c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.2.2
  have c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 34)).1
  have c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.1
  have c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.1
  have c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.1
  have c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.1
  have c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.1
  have c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.2.1
  have c1740 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.2.2
  have c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 34)).1
  have c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.1
  have c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.1
  have c1744 : (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.1
  have c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.1
  have c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.2.1
  have c1747 : (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.2.2.1
  have c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 35)).1
  have c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 35)).2.1
  have c1765 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 35)).2.2.2.2.2.2.1
  have c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 35)).2.2.2.2.2.2.2
  have c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 35)).1
  have c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.1
  have c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.1
  have c1771 : (z 87 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.1
  have c1772 : (z 189 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.1
  have c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.2.1
  have c1774 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.2.2
  have c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 35)).1
  have c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.1
  have c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.1
  have c1778 : (z 138 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.1
  have c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.1
  have c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.1
  have c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.2.1
  have c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.2.2
  have c1783 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 35)).1
  have c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.1
  have c1785 : (z 291 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.1
  have c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.1
  have c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.1
  have c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.1
  have c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.2.1
  have c1790 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.2.2
  have c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 35)).1
  have c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.1
  have c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.1
  have c1794 : (z 240 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.1
  have c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.1
  have c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.2.1
  have c1797 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.2.2.1
  have c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 36)).1
  have c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.1
  have c1815 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.2.2.2.2.2.1
  have c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.2.2.2.2.2.2
  have c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 36)).1
  have c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.1
  have c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.1
  have c1821 : (z 88 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.1
  have c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.1
  have c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.2.1
  have c1824 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.2.2
  have c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 36)).1
  have c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.1
  have c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.1
  have c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.1
  have c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.1
  have c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.1
  have c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.2.1
  have c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.2.2
  have c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 36)).1
  have c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.1
  have c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.1
  have c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.1
  have c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.1
  have c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.1
  have c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.2.1
  have c1840 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.2.2
  have c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 36)).1
  have c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.1
  have c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.1
  have c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.1
  have c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.2.1
  have c1847 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.2.2.1
  have c1848 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.2.2.2
  have c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 37)).1
  have c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.1
  have c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.2.2.2.2.2.1
  have c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.2.2.2.2.2.2
  have c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 37)).1
  have c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.1
  have c1869 : (z 191 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.1
  have c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.1
  have c1871 : (z 89 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.1
  have c1872 : (z 191 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.1
  have c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.2.1
  have c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.2.2
  have c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 37)).1
  have c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.1
  have c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.1
  have c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.1
  have c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.1
  have c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.1
  have c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.2.1
  have c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.2.2
  have c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 37)).1
  have c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.1
  have c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.1
  have c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.1
  have c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.1
  have c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.1
  have c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.2.1
  have c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.2.2
  have c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 37)).1
  have c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.1
  have c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.1
  have c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.1
  have c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.2.1
  have c1897 : (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.2.2.1
  have c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 38)).1
  have c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 38)).2.1
  have c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 38)).2.2.2.2.2.2.1
  have c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 38)).2.2.2.2.2.2.2
  have c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 38)).1
  have c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.1
  have c1919 : (z 192 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.1
  have c1920 : (z 90 = true) ∨ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.1
  have c1921 : (z 90 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.1
  have c1922 : (z 192 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.1
  have c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.2.1
  have c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.2.2
  have c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 38)).1
  have c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.1
  have c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.1
  have c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.1
  have c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.1
  have c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.1
  have c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.2.1
  have c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.2.2
  have c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 38)).1
  have c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.1
  have c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.1
  have c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.1
  have c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.1
  have c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.1
  have c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.2.1
  have c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.2.2
  have c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 38)).1
  have c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.1
  have c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.1
  have c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.1
  have c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.1
  have c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.2.1
  have c1947 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.2.2.1
  have c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 39)).1
  have c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.1
  have c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.2.2.2.2.2.1
  have c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.2.2.2.2.2.2
  have c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 39)).1
  have c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.1
  have c1969 : (z 193 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.1
  have c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.1
  have c1971 : (z 91 = true) ∨ (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.1
  have c1972 : (z 193 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.1
  have c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.2.1
  have c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.2.2
  have c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 39)).1
  have c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.1
  have c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.1
  have c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.1
  have c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.1
  have c1980 : (z 244 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.1
  have c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.2.1
  have c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.2.2
  have c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 39)).1
  have c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.1
  have c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.1
  have c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.1
  have c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.1
  have c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.1
  have c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.2.1
  have c1990 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.2.2
  have c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 39)).1
  have c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.1
  have c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.1
  have c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.1
  have c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.1
  have c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.2.1
  have c1997 : (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.2.2.1
  have c1998 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.2.2.2
  have c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 40)).1
  have c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 40)).2.1
  have c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 40)).2.2.2.2.2.2.1
  have c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 40)).2.2.2.2.2.2.2
  have c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 40)).1
  have c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.1
  have c2019 : (z 194 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.1
  have c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.1
  have c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.1
  have c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.1
  have c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.2.1
  have c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.2.2
  have c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 40)).1
  have c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.1
  have c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.1
  have c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.1
  have c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.1
  have c2030 : (z 245 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.1
  have c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.2.1
  have c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.2.2
  have c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 40)).1
  have c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.1
  have c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.1
  have c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.1
  have c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.1
  have c2038 : (z 296 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.1
  have c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.2.1
  have c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.2.2
  have c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 40)).1
  have c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.1
  have c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.1
  have c2044 : (z 245 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.1
  have c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.1
  have c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.2.1
  have c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.2.2.1
  have c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 41)).1
  have c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 41)).2.1
  have c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 41)).2.2.2.2.2.2.1
  have c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 41)).2.2.2.2.2.2.2
  have c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 41)).1
  have c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.1
  have c2069 : (z 195 = true) ∨ (z 143 = true) ∨ (z 145 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.1
  have c2070 : (z 93 = true) ∨ (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.1
  have c2071 : (z 93 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.1
  have c2072 : (z 195 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.1
  have c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.2.1
  have c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.2.2
  have c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 41)).1
  have c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.1
  have c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.1
  have c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.1
  have c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.1
  have c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.1
  have c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.2.1
  have c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.2.2
  have c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 41)).1
  have c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.1
  have c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.1
  have c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.1
  have c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.1
  have c2088 : (z 297 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.1
  have c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.2.1
  have c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.2.2
  have c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 41)).1
  have c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.1
  have c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.1
  have c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.1
  have c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.1
  have c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.2.1
  have c2097 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.2.2.1
  have c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 42)).1
  have c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 42)).2.1
  have c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 42)).2.2.2.2.2.2.1
  have c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 42)).2.2.2.2.2.2.2
  have c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 42)).1
  have c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.1
  have c2119 : (z 196 = true) ∨ (z 144 = true) ∨ (z 146 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.1
  have c2120 : (z 94 = true) ∨ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.1
  have c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.1
  have c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.1
  have c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.2.1
  have c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.2.2
  have c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 42)).1
  have c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.1
  have c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.1
  have c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.1
  have c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.1
  have c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.1
  have c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.2.1
  have c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.2.2
  have c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 42)).1
  have c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.1
  have c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.1
  have c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.1
  have c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.1
  have c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.1
  have c2139 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.2.1
  have c2140 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.2.2
  have c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 42)).1
  have c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.1
  have c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.1
  have c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.1
  have c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.1
  have c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.2.1
  have c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.2.2.1
  have c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 43)).1
  have c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.1
  have c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.2.2.2.2.2.1
  have c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.2.2.2.2.2.2
  have c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 43)).1
  have c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.1
  have c2169 : (z 197 = true) ∨ (z 145 = true) ∨ (z 147 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.1
  have c2170 : (z 95 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.1
  have c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.1
  have c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.1
  have c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.2.1
  have c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.2.2
  have c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 43)).1
  have c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.1
  have c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.1
  have c2178 : (z 146 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.1
  have c2179 : (z 146 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.1
  have c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.1
  have c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.2.1
  have c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.2.2
  have c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 43)).1
  have c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.1
  have c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.1
  have c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.1
  have c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.1
  have c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.1
  have c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.2.1
  have c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.2.2
  have c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 43)).1
  have c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.1
  have c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.1
  have c2194 : (z 248 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.1
  have c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.1
  have c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.2.1
  have c2197 : (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.2.2.1
  have c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 44)).1
  have c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.1
  have c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.2.2.2.2.2.1
  have c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.2.2.2.2.2.2
  have c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 44)).1
  have c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.1
  have c2219 : (z 198 = true) ∨ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.1
  have c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.1
  have c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.1
  have c2222 : (z 198 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.2.1
  have c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.2.2.1
  have c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.2.2.2
  have c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 44)).1
  have c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.1
  have c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.1
  have c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.1
  have c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.1
  have c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.1
  have c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.2.1
  have c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.2.2
  have c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 44)).1
  have c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.1
  have c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.1
  have c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.1
  have c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.1
  have c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.1
  have c2239 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.2.1
  have c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.2.2
  have c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 44)).1
  have c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.1
  have c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.1
  have c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.1
  have c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.1
  have c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.2.1
  have c2247 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.2.2.1
  have c2248 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.2.2.2
  have c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 45)).1
  have c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 45)).2.1
  have c2265 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 45)).2.2.2.2.2.2.1
  have c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 45)).2.2.2.2.2.2.2
  have c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 45)).1
  have c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.1
  have c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.1
  have c2270 : (z 97 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.1
  have c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.1
  have c2272 : (z 199 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.1
  have c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.2.1
  have c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.2.2
  have c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 45)).1
  have c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.1
  have c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.1
  have c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.1
  have c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.1
  have c2280 : (z 250 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.1
  have c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.2.1
  have c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.2.2
  have c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 45)).1
  have c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.1
  have c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.1
  have c2286 : (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.1
  have c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.1
  have c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.1
  have c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.2.1
  have c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.2.2
  have c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 45)).1
  have c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.1
  have c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.1
  have c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.1
  have c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.1
  have c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.2.1
  have c2297 : (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.2.2.1
  have c2309 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 46)).1
  have c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.1
  have c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.2.2.2.2.2.1
  have c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.2.2.2.2.2.2
  have c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 46)).1
  have c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.1
  have c2319 : (z 200 = true) ∨ (z 148 = true) ∨ (z 150 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.1
  have c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.1
  have c2321 : (z 98 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.1
  have c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.1
  have c2323 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.2.1
  have c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.2.2
  have c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 46)).1
  have c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.1
  have c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.1
  have c2328 : (z 149 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.1
  have c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.1
  have c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.1
  have c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.2.1
  have c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.2.2
  have c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 46)).1
  have c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.1
  have c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.1
  have c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.1
  have c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.1
  have c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.1
  have c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.2.1
  have c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.2.2
  have c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 46)).1
  have c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.1
  have c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.1
  have c2344 : (z 251 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.1
  have c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.1
  have c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.2.1
  have c2347 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.2.2.1
  have c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.2.2.2
  have c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 47)).1
  have c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.1
  have c2365 : (z 98 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.2.2.2.2.2.1
  have c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.2.2.2.2.2.2
  have c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 47)).1
  have c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.1
  have c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.1
  have c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.1
  have c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.1
  have c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.1
  have c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.2.1
  have c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.2.2
  have c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 47)).1
  have c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.1
  have c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.1
  have c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.1
  have c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.1
  have c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.1
  have c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.2.1
  have c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.2.2
  have c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 47)).1
  have c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.1
  have c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.1
  have c2386 : (z 201 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.1
  have c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.1
  have c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.1
  have c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.2.1
  have c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.2.2
  have c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 47)).1
  have c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.1
  have c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.1
  have c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.1
  have c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.2.1
  have c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.2.2.1
  have c2397 : (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.2.2.2.1
  have c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 48)).1
  have c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.1
  have c2415 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.2.2.2.2.2.1
  have c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.2.2.2.2.2.2
  have c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 48)).1
  have c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.1
  have c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.1
  have c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.1
  have c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.2.1
  have c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.2.2
  have c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 48)).1
  have c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.1
  have c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.1
  have c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.1
  have c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.1
  have c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.1
  have c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.2.1
  have c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.2.2
  have c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 48)).1
  have c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.1
  have c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.1
  have c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.1
  have c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.1
  have c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.2.1
  have c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.2.2.1
  have c2440 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.2.2.2
  have c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 48)).1
  have c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.1
  have c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.1
  have c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.1
  have c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.2.1
  have c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.2.2.1
  have c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 49)).1
  have c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.1
  have c2465 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.2.2.2.2.2.1
  have c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.2.2.2.2.2.2
  have c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 49)).1
  have c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.1
  have c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.1
  have c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.1
  have c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.2.1
  have c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.2.2
  have c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 49)).1
  have c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.1
  have c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.1
  have c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.1
  have c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.2.1
  have c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.2.2
  have c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 49)).1
  have c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.1
  have c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.1
  have c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.1
  have c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.1
  have c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.1
  have c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.2.1
  have c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.2.2
  have c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 49)).1
  have c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.1
  have c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.1
  have c2494 : (z 254 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.1
  have c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.1
  have c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.2.1
  have c2497 : (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.2.2.1
  have c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.2.2.2
  have c2503 : (z 305 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step6 49)).2.2.2.2.1
  have c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true) := (ruleClauses _ _ _ _ _ (step1 50)).1
  have c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.1
  have c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.2.2.2.2.2.1
  have c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.2.2.2.2.2.2
  have c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 50)).1
  have c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.1
  have c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.1
  have c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.1
  have c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.2.1
  have c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.2.2
  have c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 50)).1
  have c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.1
  have c2527 : (z 255 = true) ∨ (z 203 = true) ∨ (z 154 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.1
  have c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.1
  have c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.1
  have c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.2.1
  have c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.2.2
  have c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 50)).1
  have c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.1
  have c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.1
  have c2537 : (z 204 = true) ∨ (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.1
  have c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.1
  have c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.2.1
  have c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.2.2
  have c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 50)).1
  have c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.1
  have c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.1
  have c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.1
  have c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.1
  have c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.2.1
  have c2547 : (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.2.2.1
  have c2552 : (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step6 50)).2.2.2.1
  have c2557 : (z 256 = true) ∨ (z 259 = true) := (differenceClauses _ _ different).1
  have c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true) := (differenceClauses _ _ different).2
  have c2559 := derive51_2559 z c2558 c44 c148 c96
  have c2560 := derive51_2560 z c2559 c38 c2557 c89 c147
  have c2561 := derive51_2561 z c2558 c37 c95 c142
  have c2562 := derive51_2562 z c2560 c2561 c2557 c43 c90 c141
  have c2564 := derive51_2564 z c2557 c141 c40 c93 c88 c35 c191 c2542 c2491 c2397 c2445 c2484 c2488 c2538 c2439 c2475 c2525 c2389 c2432 c27 c2339 c2346 c2376 c74 c2296 c2325 c125 c137 c2241 c2282 c2288 c181 c188 c234 c2226 c2234 c226 c275 c244 c283 c2175 c2183 c2195 c292 c343 c331 c2146 c2132 c2135 c335 c393 c390 c376 c2091 c2076 c2086 c440 c448 c425 c2025 c2039 c2043 c490 c496 c481 c1989 c1996 c1982 c546 c537 c526 c1942 c1926 c1936 c591 c575 c587 c1891 c1875 c1886 c631 c640 c643 c1839 c1843 c1832 c676 c690 c696 c1789 c1797 c1776 c725 c737 c742 c793 c1739 c1746 c1725 c781 c788 c844 c1696 c1682 c1688 c826 c834 c892 c1641 c1626 c1634 c875 c883 c935 c941 c993 c1575 c1583 c1595 c931 c990 c1040 c1048 c1546 c1532 c1535 c976 c1090 c1491 c1486 c1025 c1146 c1439 c1443 c1081 c1396 c1126 c1137 c1342 c1187 c1243
  have c2565 := derive51_2565 z c541 c141 c2557 c93 c88 c35 c447 c495 c534 c538 c588 c489 c525 c439 c482 c389 c396 c426 c346 c375 c243 c338 c233 c187 c138 c126 c73 c28 c2526 c2536 c2486
  have c2566 := derive51_2566 z c141 c2557 c93 c88 c35 c184 c188 c138 c125 c80 c22 c2525 c2536 c2434 c2482 c2335 c2426 c2375
  have c2567 := derive51_2567 z c2538 c2486 c2434 c2482 c2335 c2426 c2375
  have c2568 := derive51_2568 z c592 c644 c541 c639 c442 c2565
  have c2569 := derive51_2569 z c695 c2568 c646 c689 c734 c783
  have c2570 := derive51_2570 z c833 c735 c938 c886 c882 c826 c775
  have c2571 := derive51_2571 z c1034 c982 c1032 c1082 c1132 c1138 c1233 c1338 c1286 c1282 c1226
  have c2572 := derive51_2572 z c891 c792 c843 c741 c2569 c693 c2570 c834 c936 c2571 c932 c876 c825 c782 c785 c736
  have c2573 := derive51_2573 z c1095 c1047 c942 c994 c891 c1034 c1090 c989 c2572 c845 c884 c888 c938 c925 c981 c1026 c1075 c1131 c1138 c1176 c1233 c1225 c1338 c1326 c1375 c1431 c1476 c1487 c1537
  have c2574 := derive51_2574 z c1095 c2573 c996 c1039 c1089 c1134 c1183
  have c2575 := derive51_2575 z c1233 c1135 c1338 c1286 c1282 c1226 c1175
  have c2576 := derive51_2576 z c1234 c1336 c1187 c1136 c1182 c1276 c1280 c1332 c1230 c1382 c1267 c1432 c1482 c1323 c1488 c1368 c1583 c1417 c1473 c1688 c1636 c1529 c1632
  have c2577 := derive51_2577 z c1382 c1432 c1482 c1488 c1583 c1688 c1636 c1632 c1576
  have c2578 := derive51_2578 z c1291 c1192 c1243 c1141 c2574 c1093 c2575 c1234 c1336 c2576 c1185 c2577 c1332 c1276 c1225
  have c2579 := derive51_2579 z c1445 c1342 c1394 c1291 c1389 c1440 c2578 c1245 c1284 c1288 c1338 c1325 c1381 c1426 c1475 c1487 c1531 c1584 c1576 c1686 c1681 c1726 c1775 c1831 c1876 c1887 c1937
  have c2580 := derive51_2580 z c1445 c2579 c1396 c1439 c1484 c1533
  have c2581 := derive51_2581 z c1583 c1485 c1688 c1636 c1632 c1576 c1525
  have c2582 := derive51_2582 z c1584 c1383 c1433 c1537 c1486 c1481 c1532 c1626 c1630 c1580 c1567 c1524 c1468 c1417 c1428 c1380 c1326 c1374 c1337 c1275 c1318 c1267 c1284 c1295 c1233 c1224 c1227 c1242 c1168 c1185 c1178 c1191 c1117 c1128 c1139 c1143 c1089 c1074 c1081 c1096 c1018 c1028 c1038 c1042 c967 c988 c978 c991 c924 c930 c933 c945 c868 c876 c887 c892 c817 c825 c834 c841 c774 c777 c783 c795 c718 c728 c735 c742 c667 c678 c688 c693 c630 c634 c645 c576 c583 c592 c537 c543 c495 c442
  have c2583 := derive51_2583 z c1983 c1668 c1717 c1773 c1818 c1867 c1923 c1930 c1968 c1976 c2017 c2025 c2036 c2073 c2077 c2133 c2118 c2129 c2182 c2167 c2185 c2223 c2232 c2284 c2268 c2279 c2385 c2329
  have c2584 := derive51_2584 z c2186 c2237 c2181 c2130 c2078 c2074 c2018
  have c2585 := derive51_2585 z c1784 c2433 c1575 c1628 c1682 c1732 c1782 c1832 c1882 c1888 c1983 c2583 c1674 c1724 c1774 c1824 c1874 c1924 c1930 c1980 c2025 c2036 c2133 c2584 c2283 c2185 c2336 c2387 c2331 c2382 c2476 c2480 c2430 c2417 c2374 c2318 c2267 c2278 c2176 c2224 c2077 c2168 c2117
  have c2586 := derive51_2586 z c2191 c2092 c2041 c1942 c1891 c1784 c1840 c1641 c1993 c2143 c2557 c141 c93 c35 c2536 c1542 c1593 c1491 c2580 c1392 c1443 c1341 c2581 c1584 c1686 c2582 c1434 c1535 c2585 c1626 c1630 c1578 c1682 c1618 c1732 c1782 c1667 c1832 c1723 c1882 c1888 c1768 c1983 c1817 c1873 c1918 c1929 c1967 c1979 c2032 c2035 c2023 c2082 c2134 c2068 c2183 c2235 c2117 c2129 c2284 c2226 c2173 c2385 c2327 c2218 c2267
  have c2587 := derive51_2587 z c2191 c2092 c2041 c1942 c1891 c1845 c1797 c1993 c2143 c1692 c1744 c1641 c1784 c1840 c1739 c2586 c1595 c1634 c1638 c1688 c1675 c1731 c1776 c1825 c1881 c1888 c1926 c1983 c1975 c2031 c2035 c2087
  have c2588 := derive51_2588 z c2191 c2092 c2041 c1942 c1891 c1993 c1845 c2587 c1746 c1789 c1839 c1884 c1933
  have c2589 := derive51_2589 z c2219 c2317 c2418 c2422 c2370 c2366 c2310 c2259
  have c2590 := derive51_2590 z c1380 c1376 c1423 c1429
  have c2592 := derive51_2592 z c1122 c1118 c1171 c1165 c1210
  have c2593 := derive51_2593 z c1026 c1037 c975 c984 c933 c945 c892 c841 c742 c795 c834 c838 c887 c881
  have c2594 := derive51_2594 z c1510 c1559
  have c2595 := derive51_2595 z c1429 c1378 c1326 c1471 c1373 c1275 c2594 c1465 c1415 c1365 c1315 c1322 c1272 c1217 c1229 c1187 c1176 c1125 c2592 c1079 c1134 c1083 c1095 c1042 c991 c2593
  have c2596 := derive51_2596 z c1175 c1125 c1228 c1279 c2593 c1223 c1321 c1079 c1360 c1118 c1315 c1172 c1265 c1215
  have c2597 := derive51_2597 z c1129 c2593 c1123 c1080
  have c2598 := derive51_2598 z c2597 c1076 c1025 c1037 c988 c933 c945 c892 c841 c742 c795 c834 c838 c887 c881 c926
  have c2599 := derive51_2599 z c1233 c1187 c1134 c1083 c1095 c1042 c991 c2596 c1176 c1277 c1268 c1217 c2598
  have c2600 := derive51_2600 z c1226 c1230 c1279 c1273
  have c2601 := derive51_2601 z c1277 c1321 c1273 c1176 c1315 c1223 c1125 c1265 c2593 c1215 c1079 c1165 c1122
  have c2602 := derive51_2602 z c2601 c1268 c1279 c1217 c1175 c2598
  have c2603 := derive51_2603 z c1533 c1577 c1526 c1568 c1619 c1487 c1475 c1517 c1434 c1383 c1395 c1342 c1291 c2590 c1337 c1284 c1233 c1245 c1192 c1141 c2595 c1427 c1325 c1469 c1418 c1367 c2600 c1187 c2599 c1134 c1083 c1409 c1095 c1042 c991 c2602
  have c2604 := derive51_2604 z c1418 c1422 c1472 c1459 c1515 c1560
  have c2605 := derive51_2605 z c1187 c1176 c1134 c1083 c1125 c1095 c1042 c991 c2593 c1031 c1035 c988 c934 c945 c883 c892 c843 c742 c795 c694 c734 c689 c638 c586 c582 c526
  have c2606 := derive51_2606 z c1117 c1173
  have c2607 := derive51_2607 z c2606 c1123 c1168
  have c2608 := derive51_2608 z c1533 c275 c2318 c2367 c2420 c2117 c2167 c2018 c1967 c1868 c1817 c1718 c1667 c2220 c2271 c2266 c2360 c2416 c2466 c2516 c12 c64 c116 c166 c216 c222 c272 c317 c328 c380 c425 c436 c484 c533 c544 c592 c641 c2603 c1579 c1573 c1621 c1523 c1530 c1487 c1476 c1434 c1425 c1383 c1395 c1342 c1291 c2604 c1379 c1337 c1326 c1284 c1233 c1275 c1245 c1192 c1141 c2605 c1181 c1185 c1229 c1131 c1138 c1095 c1084 c1042 c1033 c991 c2607 c1080 c1026 c987 c934 c945 c883 c892 c843 c742 c795 c694 c734 c689 c638 c586 c582 c526
  have c2609 := derive51_2609 z c1234 c1283 c1142 c1095 c1191 c1185 c1042 c1244 c1084 c1136 c991 c1292 c1033 c1131 c1182 c1393 c1276 c1229 c1384 c1325 c2607 c1485 c1080 c1026 c975 c987 c934 c945 c883 c892 c843 c742 c795 c837 c876 c880 c929 c923 c968 c1073 c1118 c1223 c1268 c1317 c1373 c1377 c1429
  have c2610 := derive51_2610 z c1441 c1234 c1283 c2609 c1139 c1145 c1198 c1245 c1342 c1395 c1339
  have c2611 := derive51_2611 z c2610 c1233 c1286 c1334 c1383 c1436 c1487 c1482 c1530 c1579 c1573 c1618 c1667
  have c2612 := derive51_2612 z c1184 c1133
  have c2615 := derive51_2615 z c1342 c1291 c1245 c1192 c1141
  have c2616 := derive51_2616 z c1434 c1438 c1487 c1481 c1526
  have c2617 := derive51_2617 z c1526 c1530 c1579 c1573 c1618 c1667
  have c2618 := derive51_2618 z c2616 c2617 c1487 c1383 c1441 c1395 c1342 c1291 c1337 c1275 c1284 c1233 c1181 c2615 c1245 c2611 c1192 c1138
  have c2619 := derive51_2619 z c2616 c2617 c1487 c1383 c2618 c1331 c1376 c1425
  have c2620 := derive51_2620 z c1475 c1379 c1579 c1528 c1523 c1418 c1373 c1323 c1273
  have c2621 := derive51_2621 z c1332 c2620 c1476 c1429 c2590 c1577 c1468 c1517
  have c2622 := derive51_2622 z c1383 c1288 c1226 c1230 c2621 c1326 c2600 c1279 c1427 c1318 c1367
  have c2623 := derive51_2623 z c1342 c1291 c1337 c1275 c1284 c1233 c1229 c2615 c1245 c1181 c2607 c1185 c1192 c1131 c1138 c1080 c1084 c1095 c1026 c1033 c1042 c993 c987 c934 c945 c883 c892 c843 c747 c793 c691 c784 c592 c733 c645 c544 c639 c539 c488 c436 c376 c432
  have c2624 := derive51_2624 z c1533 c2616 c2617 c1487 c1383 c1441 c1395 c1342 c2622 c2619 c2623 c1331 c1376 c1425
  have c2625 := derive51_2625 z c592 c645 c544 c584 c539 c488 c436 c376 c432
  have c2626 := derive51_2626 z c2625 c641 c598
  have c2627 := derive51_2627 z c534 c638 c634 c435 c586 c582 c526 c475
  have c2628 := derive51_2628 z c376 c380 c328 c268 c324
  have c2629 := derive51_2629 z c2360 c2309
  have c2630 := derive51_2630 z c478 c529 c473 c422 c370 c310 c366
  have c2631 := derive51_2631 z c1342 c1291 c1225 c1276 c1337 c1284 c1233 c2615 c1245 c1187 c2605 c1145
  have c2632 := derive51_2632 z c1337 c1233 c1187 c2605 c1134 c1083 c1175 c1277 c1095 c1042 c991 c2598 c892 c1217 c945 c1168 c984 c1117 c1037 c1080
  have c2633 := derive51_2633 z c683 c585 c2630 c575 c788 c736 c732 c676
  have c2634 := derive51_2634 z c275 c2628 c436 c484 c544 c592 c2626 c694 c742 c791 c533 c2318 c2367 c2420 c1683 c1727 c1725 c1676 c1776 c1637 c1625 c1877 c1584 c1533 c1545 c1492 c1441 c2608 c2168 c2269 c2616 c1395 c1342 c1291 c2617 c1487 c1383 c2624 c2629 c2416 c2466 c2516 c12 c64 c116 c166 c216 c222 c272 c317 c328 c425 c2631 c1288 c2615 c1245 c1192 c2632 c1335 c1234 c1281 c1183 c1176 c1137 c1084 c1095 c1033 c1042 c993 c892 c945 c844 c884 c839 c2633 c586 c526 c530 c478 c474 c418
  have c2635 := derive51_2635 z c526 c530 c478 c474 c418
  have c2636 := derive51_2636 z c586 c683 c788 c784 c736 c732 c676 c625
  have c2637 := derive51_2637 z c526 c530 c2635 c478 c367 c474
  have c2638 := derive51_2638 z c222 c271 c210 c159 c116 c58 c5 c2516 c2460
  have c2639 := derive51_2639 z c676 c680 c628 c624 c568
  have c2640 := derive51_2640 z c572 c568 c520 c516 c460 c409
  have c2641 := derive51_2641 z c1729 c1775 c1679 c1879 c1828 c1718 c1823
  have c2642 := derive51_2642 z c2641 c1775 c1679 c1879 c1828 c1874 c1823 c1772 c1722 c1759 c1815 c1860 c1909 c1921 c1965 c2018 c2010 c2059 c2119
  have c2643 := derive51_2643 z c2641 c2642 c1776 c1680 c1877 c1723 c1768 c1817
  have c2644 := derive51_2644 z c1342 c1291 c2631 c1288 c1326 c2615 c1245 c1335 c1042 c1192 c1234 c1281 c1095 c1183 c1176 c1137
  have c2645 := derive51_2645 z c833 c2570 c934
  have c2646 := derive51_2646 z c1487 c1476 c1434 c1383 c1425 c1395 c1342 c2644 c2615 c1288 c1232 c1331 c1275
  have c2647 := derive51_2647 z c1545 c1492 c1441 c1533 c2646 c1485 c1481 c1529 c1431 c1438 c1395 c1384 c2615 c1333 c1287 c1330 c1326 c1380 c1367 c1423 c1468
  have c2648 := derive51_2648 z c575 c477 c676 c680 c2639 c628 c517 c624
  have c2649 := derive51_2649 z c694 c742 c791 c533 c327 c425 c2637 c586 c2636 c683 c844 c892 c941 c2647 c1042 c994 c2645 c736 c834 c787 c782 c883 c936 c876 c880 c2648 c731 c830 c576 c817 c678 c774 c718
  have c2650 := derive51_2650 z c2360 c2629 c2266 c2269 c2220
  have c2651 := derive51_2651 z c1637 c1575 c1584 c2649
  have c2652 := derive51_2652 z c2651 c1631 c1725 c1676
  have c2653 := derive51_2653 z c1729 c1776 c1680 c1877 c1723 c1768 c1817
  have c2654 := derive51_2654 z c1483 c1623 c1573 c1523 c1530 c1480 c1425 c1437 c1395 c1384 c2615 c1333 c1287 c1330 c1326 c1379 c1418 c1373
  have c2655 := derive51_2655 z c1635 c1632 c1581 c1534 c2653 c1679 c2654 c1673 c2641 c1718 c1827 c1767
  have c2656 := derive51_2656 z c1591 c1783 c1734 c1683 c1834 c2125 c2177 c2226 c2275 c2327 c2376 c2425 c2478 c2532 c28 c80 c132 c138 c233 c2589 c2318 c2367 c2420 c2474 c2524 c20 c72 c124 c174 c180 c230 c275 c286 c338 c383 c394 c442 c491 c2626 c2628 c436 c484 c533 c544 c592 c2627 c694 c742 c791 c2650 c2416 c2466 c2516 c12 c64 c116 c166 c216 c222 c272 c317 c328 c425 c2637 c586 c2636 c2630 c683 c844 c2648 c892 c736 c941 c2645 c994 c1042 c2652 c1588 c1545 c1492 c1441 c2655 c1626 c1725 c2634 c1776 c2027 c1825 c1926
  have c2657 := derive51_2657 z c791 c483 c437 c384 c533 c327 c425 c2637 c586 c2636 c683 c844 c892 c941 c1042 c994 c2645 c736 c834 c787 c2648 c883 c936 c731 c782 c478 c576 c529 c876 c880 c678 c524 c830 c618 c817 c674 c774
  have c2658 := derive51_2658 z c328 c377 c275 c317 c176 c180 c229 c223
  have c2659 := derive51_2659 z c176 c180 c229 c223 c268
  have c2660 := derive51_2660 z c341 c533 c483 c437 c384 c394 c333 c285 c442 c2627 c234 c491 c544 c137 c641 c694 c742 c2657 c2658 c2659 c225 c275 c131 c179 c379 c79 c323 c2531 c218 c222 c173 c272 c209 c123 c166 c71 c110 c19 c57 c2523 c12 c2480 c2473 c2510 c2375 c2459 c2422 c2416 c2368 c2317 c2360 c2629 c2329 c2266 c2269 c2225 c2650 c2210 c2173 c2159 c2123 c2116 c2060 c2070 c2020
  have c2661 := derive51_2661 z c426 c487 c434 c383 c286 c331 c233 c275 c187 c138 c181
  have c2662 := derive51_2662 z c286 c335 c390 c393 c490 c448
  have c2663 := derive51_2663 z c2661 c375 c2662 c283 c338 c383 c436
  have c2664 := derive51_2664 z c375 c332
  have c2665 := derive51_2665 z c341 c2660 c2663 c285 c2664 c326 c379 c382 c335 c234 c281 c137 c176 c180 c230 c217 c273 c318
  have c2666 := derive51_2666 z c234 c281 c137 c176 c180 c131 c230 c167 c79 c124 c2531 c66 c13 c2524 c2468 c2478 c2428
  have c2667 := derive51_2667 z c187 c138 c181 c226
  have c2669 := derive51_2669 z c137 c176 c180 c229 c131 c168 c79 c117 c2531 c72 c14 c2517 c2480 c2474 c2375 c2418 c2367 c2324 c2327 c2278
  have c2670 := derive51_2670 z c234 c286 c334 c137 c2669 c225 c275 c179 c131 c2628 c79 c174 c2531 c118 c65 c20 c2518 c2467 c2478 c2424 c2376 c2368 c2317 c2277
  have c2671 := derive51_2671 z c187 c138 c126 c73 c28
  have c2672 := derive51_2672 z c2283 c286 c334 c2531 c2670 c2628 c2235 c174 c2134 c2186 c118 c2083 c2035 c2181 c2232 c65 c1984 c20 c1885 c2518 c2467 c2478 c2424 c2368 c2317 c2274 c2218 c2167 c2124 c2130 c2068 c2025 c2017 c1974 c1977 c1928
  have c2673 := derive51_2673 z c218 c267 c327 c323 c379
  have c2674 := derive51_2674 z c2235 c2186 c2232 c2280 c2329 c2323 c2368
  have c2675 := derive51_2675 z c2375 c276 c2368 c2372 c2327 c2422 c2323 c2359 c2226 c2409 c2273 c2316 c2260 c2175 c2465 c2220 c2209 c2510 c2166 c2172 c5 c2110 c2118 c2129 c63 c2059 c2067 c2087 c2076 c110 c2019 c2027 c2016 c1983 c159 c1973 c1977 c1960 c1909 c1931 c222 c1935 c1923 c1866 c1881 c268 c1834 c1873 c1810 c1759 c328 c1783 c1823 c1830 c1770 c2657 c1780 c1716 c1725 c1737 c1722 c1660 c1609 c1684 c1695 c1668 c1679 c1633 c1642 c1617 c1626 c1575 c1587 c1593 c1534 c1566 c1569 c1545 c1483 c1510 c1520 c1527 c1492 c1443 c1470 c1459 c1480 c1422 c1426 c1437 c1368 c1375 c1395 c1384 c1329 c1335 c2615 c1287
  have c2676 := derive51_2676 z c2460 c2509 c11 c58 c109 c165
  have c2677 := derive51_2677 z c2218 c2222 c2271 c2265 c2310
  have c2678 := derive51_2678 z c1983 c2075 c1980 c2018 c1937 c2027 c2071 c1973 c1833 c1926 c2110 c1875 c2065 c2015 c1965 c1915 c1872 c1829 c1787 c1734 c1695 c1642 c2656
  have c2679 := derive51_2679 z c1787 c2656
  have c2680 := derive51_2680 z c1830 c1826 c1873 c1879
  have c2681 := derive51_2681 z c1983 c2075 c2271 c2168 c2220 c2117 c2215 c2678 c2023 c2029 c1967 c1976 c1925 c1937 c1833 c2680 c1787 c1734 c1695 c1642 c2679
  have c2682 := derive51_2682 z c1787 c1734 c1695 c1642 c2679
  have c2683 := derive51_2683 z c2027 c1925 c1826 c2680 c1879 c1967 c1918
  have c2684 := derive51_2684 z c2072 c2068 c2121 c2115 c2160 c2209
  have c2685 := derive51_2685 z c2225 c2133 c2179 c2126 c2075 c2087 c1983 c2681 c2269 c2167 c2684 c2029 c1976 c2683 c1937 c2682 c1833
  have c2686 := derive51_2686 z c2225 c2133 c2523 c2671 c233 c286 c2673 c334 c394 c442 c491 c383 c2626 c436 c484 c544 c592 c533 c2627 c694 c742 c276 c2318 c2420 c2685 c2177 c2218 c2222 c2677 c2271 c2173 c2210 c2415 c2130 c2123 c2159 c2676 c2087 c2076 c2116 c2060 c221 c1983 c2025 c2070 c2009 c2638 c2020 c1973 c1966 c1910 c327 c324 c272 c1977 c1920 c1859 c426 c374 c259 c1935 c1931 c1873 c1816 c1760 c475 c315 c360 c1834 c1881 c1830 c1709 c409 c421 c1783 c1776 c1823 c465 c472 c1725 c1737 c1770 c1720 c510 c559 c518 c528 c1695 c1684 c1677 c1673 c1666 c567 c586 c2636 c576 c1642 c1633 c1630 c1623 c1610 c627 c615 c683 c619 c1591 c1587 c1534 c1576 c1559 c1570 c660 c671 c677 c1545 c1483 c1525 c1516 c1522 c1460 c709 c721 c735 c732 c1492 c1443 c1468 c1479 c1417 c1409 c765 c774 c834 c782 c1426 c1437 c1377 c1369 c810 c821 c830 c883 c1395 c1384 c1335 c859 c880 c1342 c1327 c1293 c922 c925 c936 c1285 c978 c984 c1243 c1239 c1026 c1033 c1189 c1086
  have c2687 := derive51_2687 z c2536 c2671 c137 c276 c179 c341 c233 c286 c334 c394 c442 c491 c383 c2626 c131 c79 c2531 c1891 c1792 c1741 c1843 c1993 c2433 c2387 c2283 c2672 c436 c484 c533 c544 c592 c2627 c694 c742 c2673 c173 c123 c71 c19 c2523 c2480 c2473 c2375 c2674 c2237 c2133 c2675 c2329 c2225 c2686 c2267 c2317 c2589 c2173 c2422 c2370 c2177 c2221 c2130 c2123 c2366 c2087 c2076 c2310 c1983 c2025 c2216 c2160 c2109 c2072 c2066 c2018 c2010 c2665 c1967 c1979 c1959 c1937 c1926 c1919 c1916 c1860 c1833 c1875 c1870 c1809 c1820 c1827 c1766 c1773 c1720 c1785 c1781 c1710 c1731 c1738 c1659 c1670 c1695 c1684 c1680 c1622 c1616 c1630 c1642 c1633 c1575 c1568 c1560 c1591 c1587 c1534 c1517 c1529 c1509 c1545 c1483 c1480 c1469 c1466 c1492 c1443 c1425 c1437 c1420 c1395 c1384 c1373 c2615 c1333 c1330 c1287
  have c2688 := derive51_2688 z c2536 c2671 c137 c131 c79 c2531 c276 c179 c2687 c2426 c2430 c2480 c2467 c2523 c14 c65 c123
  have c2689 := derive51_2689 z c2536 c2671 c137 c131 c79 c2531 c1993 c233 c2433 c286 c334 c2688 c325 c275 c180 c229 c2659 c168 c2658 c117 c72 c14 c2517 c2480 c2474 c2426 c2375 c2418 c2387 c2670 c2276 c2367 c2324 c2283 c2235 c2231 c2268 c2134 c2181 c2217 c2174 c2035 c2118 c2128 c2078
  have c2691 := derive51_2691 z c2476 c2425 c2382 c2385 c2336
  have c2692 := derive51_2692 z c45 c2484 c2539 c2433 c39 c142 c2557 c191 c2564 c2542 c36 c2441 c2385 c2691 c88 c2392 c2336 c2284 c2343 c2532 c2426 c2430 c2566 c2331 c2233 c2242 c28 c2480 c2417 c2467 c244 c2671 c2193 c80 c132 c2374 c2318 c2523 c292 c233 c2267 c2278 c2224 c14 c341 c2230 c2168 c2176 c65 c2187 c2117 c2125 c123 c168 c2145 c2134 c2085 c2074 c179 c217 c2092 c2077 c2043 c2018 c229 c282 c2031 c2035 c1978 c1967 c285 c273 c332 c338 c1989 c1993 c1931 c1924 c318 c384 c394 c1939 c1947 c1881 c1868 c379 c367 c433 c442 c1889 c1896 c1828 c1817 c423 c430 c493 c1846 c1838 c1788 c1780 c1774 c468 c486 c476 c1791 c1733 c1726 c1718 c517 c544 c534 c525 c1745 c1696 c1687 c1675 c1667 c577 c573 c592 c641 c583 c1641 c1634 c1583 c1627 c1624 c635 c632 c618 c1595 c1546 c1578 c1568 c693 c690 c682 c667 c1491 c1531 c1535 c1517 c748 c740 c732 c723 c1488 c1481 c1474 c790 c796 c782 c768 c1445 c1434 c1383 c1428 c1418 c846 c838 c832 c817 c1392 c1378 c891 c884 c880 c1341 c1335 c1331 c933 c926 c1289 c1281 c996 c975 c986 c1246 c1231 c1038 c1083 c1188
  have c2693 := derive51_2693 z c89 c141 c2558
  have c2694 := derive51_2694 z c45 c2693 c42 c142 c2564 c2557 c2542 c2443 c2385 c2343 c2538 c2433 c2692 c2339 c2295
  have c2695 := derive51_2695 z c2693 c142 c191 c2557 c45 c42 c2564 c2538 c2542 c36 c2443 c2385 c2433 c2491 c88 c2343 c2694 c2392 c2289 c2338 c2293 c2326 c2381 c2239 c2247 c2275 c2426 c2189 c2196 c2232 c2531 c2146 c2176 c22 c2091 c2125 c2136 c73 c131 c2088 c2082 c138 c176 c2034 c2045 c1983 c2026 c184 c233 c225 c281 c1992 c1975 c244 c285 c326 c337 c1941 c1935 c1932 c292 c343 c375 c390 c393 c1889 c1893 c1839 c1876 c431 c448 c440 c1846 c1825 c487 c476 c496 c1792 c1788 c1782 c546 c525 c537 c581 c1741 c1734 c1683 c1726 c591 c588 c626 c1695 c1675 c634 c683 c644 c675 c731 c1642 c1635 c1632 c692 c735 c776 c1591 c1586 c1576 c741 c793 c787 c825 c1539 c1543 c1525 c846 c840 c888 c881 c1489 c1497 c1482 c892 c934 c983 c926 c1446 c1439 c1426 c941 c994 c975 c1392 c1375 c1386 c1042 c1031 c1035 c1338 c1087 c1284 c1233 c1143 c1190
  have c2696 := derive51_2696 z c2693 c142 c2557 c2695 c93 c30
  have c2697 := derive51_2697 z c2557 c148 c90
  have c2698 := derive51_2698 z c45 c2696 c2697 c2558 c147 c38 c2541 c92 c30 c34 c88 c140 c2538 c22 c2532 c190 c196 c2484 c2433 c2495 c73 c131 c2476 c246 c2442 c176 c2382 c291 c2385 c2691 c2391 c225 c237 c2326 c2343 c2289 c2296 c288 c281 c2275 c2242 c334 c344 c326 c2238 c2232 c2191 c383 c392 c375 c2184 c2133 c2176 c431 c441 c435 c2145 c2125 c487 c476 c493 c2092 c2085 c2082 c540 c546 c525 c581 c2041 c2036 c2026 c592 c641 c588 c626 c1989 c1993 c1975 c634 c683 c675 c731 c1939 c1947 c1932 c694 c735 c776 c1889 c1896 c1876 c742 c793 c787 c825 c1846 c1825 c1836 c843 c840 c881 c1791 c1788 c1782 c898 c890 c926 c1745 c1734 c1683 c1726 c946 c940 c975 c987 c1692 c1675 c992 c1031 c1038 c1641 c1635 c1041 c1076 c1084 c1094 c1593 c1589 c1125 c1133 c1142 c1191 c1546 c1181 c1185 c1492 c1237 c1243 c1441 c1296 c1342
  have c2700 := derive51_2700 z c1832 c1880 c1929 c1923 c1968 c2017
  have c2701 := derive51_2701 z c741 c695
  have c2702 := derive51_2702 z c2701 c692 c748
  have c2703 := derive51_2703 z c647 c644 c541 c640 c584 c533 c490 c493 c434 c444 c383 c394 c346 c340 c292 c284 c233 c241 c190 c193 c2558 c134 c144 c92
  have c2704 := derive51_2704 z c2703 c597 c594 c746 c640 c683
  have c2705 := derive51_2705 z c592 c640 c596 c590 c544 c534 c483 c494 c447 c440 c384 c394 c333 c344 c290 c297 c234 c244 c183 c2558 c194 c147 c140 c92
  have c2706 := derive51_2706 z c2704 c592 c2705 c633 c646 c584 c544 c533 c497 c490 c434 c444 c383 c394 c340 c347 c284 c294 c233 c244 c190 c2558 c197 c134 c144 c92
  have c2707 := derive51_2707 z c692 c2706
  have c2708 := derive51_2708 z c2707 c694 c641 c747 c744 c684 c739 c633 c590 c795 c784 c593 c544 c534 c845 c833 c483 c494 c889 c896 c446 c440 c934 c983 c942 c392 c384 c333 c991 c1043 c341 c293 c1039 c290 c244 c1084 c1095 c234 c2558 c194 c1133 c1145 c1196 c183 c1189 c1242 c146 c140 c1234 c1291 c37 c82 c1283 c29 c1339 c1343 c2543 c2540 c1384 c1395 c2484 c2433 c2494 c1433 c1496 c1445 c2444 c2396 c1489 c1542 c2390 c2342 c1534 c1591 c2334 c2291 c1583 c1639 c2283 c2240 c1643 c1684 c2243 c2184 c2194 c2133 c1695 c1733 c2144 c2096 c1796 c1745 c2042 c1842 c1789 c1943 c1883 c1834
  have c2709 := derive51_2709 z c2708 c742 c691 c592 c2705 c645 c648 c584 c544 c533 c490 c496 c434 c442 c383 c391 c343 c340 c284 c294 c233 c244 c196 c2693 c142
  have c2710 := derive51_2710 z c2709 c2708 c742 c691 c645 c594 c640
  have c2711 := derive51_2711 z c2693 c142 c2557 c96 c93 c191 c244 c292 c341 c442 c495 c498 c394 c534 c538 c434 c587 c389 c526 c475 c432 c376 c325 c336 c234 c282 c183 c137 c226 c87 c132 c35 c74 c21 c2532 c2698 c2476 c2425
  have c2712 := derive51_2712 z c298 c342 c97 c391 c498
  have c2713 := derive51_2713 z c2693 c142 c2557 c96 c243 c93 c191 c392 c348 c345 c493 c284 c239 c340 c134 c138 c188 c175 c231 c276 c325 c388 c381 c483 c426 c536 c587 c531
  have c2714 := derive51_2714 z c2693 c142 c2557 c191 c96 c2711 c243 c2712 c2713 c442 c495 c396 c534 c439 c489
  have c2715 := derive51_2715 z c294 c290 c340 c238 c346 c225 c281 c392 c326 c493 c375 c387 c431 c484 c476 c585 c525
  have c2716 := derive51_2716 z c541 c2714 c2557 c90 c145 c192 c241 c2697 c184 c188 c139 c94 c150 c2715 c342 c293 c391 c444 c284 c333 c237 c495 c490 c386 c231 c276 c538 c587 c381 c475 c526
  have c2717 := derive51_2717 z c342 c293 c391 c444 c283 c495 c490 c384 c388 c538 c587 c336 c526 c376 c475
  have c2718 := derive51_2718 z c2717 c294 c289 c345 c334 c383 c446
  have c2719 := derive51_2719 z c541 c2714 c192 c2697 c241 c2716 c2718
  have c2720 := derive51_2720 z c2558 c190 c134 c144 c92
  have c2721 := derive51_2721 z c439 c495
  have c2722 := derive51_2722 z c289 c334 c383 c2721 c442 c391 c345
  have c2723 := derive51_2723 z c2720 c233 c2722 c195 c245
  have c2724 := derive51_2724 z c239 c195
  have c2725 := derive51_2725 z c392 c343 c493 c334 c287 c435 c281 c375 c326
  have c2726 := derive51_2726 z c2723 c2724 c198 c242 c238 c291 c2725 c442 c344 c495 c340 c434 c396 c446 c46
  have c2727 := derive51_2727 z c2723 c2724 c2726 c196 c498 c442 c391 c292 c348
  have c2728 := derive51_2728 z c2558 c147 c702 c38 c87 c846 c2541 c2538 c892 c888 c2483 c2495 c2480 c941 c938 c983 c2446 c2391 c2426 c2375 c2437 c994 c980 c2324 c2384 c2333 c1042 c1091 c1026 c1036 c2268 c2217 c2345 c2327 c2296 c1075 c1084 c2241 c2281 c2285 c1123 c1133 c1144 c1127 c2238 c2231 c2180 c1168 c1192 c1185 c1182 c2184 c2195 c2133 c2126 c2174 c1217 c1241 c1232 c1238 c2142 c2087 c2075 c2118 c2067 c1280 c1273 c1284 c1294 c2091 c2045 c2034 c2027 c2024 c1326 c1318 c1333 c1342 c1992 c1983 c1978 c1968 c1375 c1386 c1367 c1393 c1941 c1935 c1931 c1917 c1444 c1434 c1423 c1427 c1889 c1881 c1874 c1818 c1492 c1483 c1479 c1846 c1831 c1767 c1541 c1535 c1532 c1788 c1730 c1590 c1632 c1582
  have c2729 := derive51_2729 z c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2723 c2727 c240 c198 c242 c291 c284 c344 c392 c493 c237 c189 c139 c333 c2558 c683 c386 c484 c437 c585 c432 c381 c276 c280 c231 c330 c317 c181 c267 c373 c131 c224 c418 c467 c79 c168 c479 c523 c34 c117 c576 c568 c617 c72 c625 c677 c14 c24 c673 c735 c732 c2517 c2528 c718 c793 c790 c782 c2474 c767 c840 c832 c823 c2418 c2367 c882 c868 c917 c929 c973 c1018 c1067 c2728 c146 c45 c896 c37 c86 c848 c942 c938 c2545 c2533 c890 c991 c980 c2492 c2485 c2481 c984 c1026 c2441 c2431 c2438 c2378 c1033 c1044 c1075 c1086 c2384 c2395 c2333 c2324 c1096 c1138 c1123 c1127 c2330 c2342 c2293 c2268 c2217 c1141 c1183 c1168 c1179 c2276 c2225 c2287 c1194 c1246 c1217 c1232 c2174 c2234 c2245 c1235 c1291 c1273 c1288 c2118 c2067 c2183 c2177 c2192 c1282 c1329 c1318 c1334 c1383 c1344 c2143 c2131 c2135 c2093 c1379 c1367 c1392 c2089 c2081 c2047 c1432 c1435 c1423 c1441 c1493 c2039 c2031 c2024 c1482 c1468 c1490 c1989 c1996 c1981 c1968 c1532 c1517 c1540 c1546 c1938 c1931 c1917 c1588 c1573 c1582 c1880 c1634 c1629 c1826 c1775 c1683 c1732
  have c2730 := derive51_2730 z c71 c118 c167 c223 c268 c279 c329
  have c2731 := derive51_2731 z c2533 c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2723 c189 c139 c84 c2558 c146 c37 c2545 c2492 c2441 c2727 c240 c198 c45 c242 c291 c284 c344 c392 c493 c2729 c483 c536 c587 c582 c385 c237 c683 c22 c26 c80 c132 c232 c2730 c65 c13 c123 c2530 c2524 c168 c2476 c2487 c2468 c217 c273 c2434 c2417 c280 c318 c2383 c2395 c2377 c2374 c2318 c375 c367 c2342 c2331 c2335 c2267 c480 c2291 c2281 c2288 c2230 c468 c2224 c2234 c2245 c2176 c2125 c517 c2168 c2183 c2192 c2137 c573 c2117 c2143 c2084 c2095 c2033 c629 c618 c2074 c2077 c2042 c1993 c667 c679 c2018 c2028 c723 c735 c732 c1978 c1967 c1985 c768 c779 c793 c790 c1931 c1924 c1943 c1939 c817 c829 c848 c840 c1881 c1868 c1897 c1889 c1839 c882 c873 c890 c896 c1831 c1781 c1817 c1796 c1846 c918 c929 c946 c988 c938 c1788 c1738 c1774 c1741 c967 c979 c991 c1033 c1044 c1683 c1728 c1718 c1646 c1695 c1030 c1023 c1096 c1678 c1591 c1076 c1086 c1068 c1141 c1631 c1125 c1134 c1117 c1194 c1588 c1183 c1177 c1242 c1545 c1232 c1291 c1492 c1288 c1441 c1344
  have c2732 := derive51_2732 z c2426 c2482
  have c2733 := derive51_2733 z c2525 c24 c2472 c2468 c20 c2522 c72 c2509 c2459 c124 c11 c2676 c174 c58 c221 c274 c109 c280 c210 c375 c259 c428 c322 c368
  have c2734 := derive51_2734 z c2533 c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2723 c189 c139 c84 c2558 c146 c37 c2545 c2492 c2441 c2727 c240 c198 c45 c242 c291 c284 c344 c392 c493 c2729 c483 c536 c587 c582 c531 c385 c237 c683 c2731 c2732 c2475 c2525 c2432 c2429 c2438 c80 c24 c2383 c2395 c132 c2342 c232 c2291 c2733 c2518 c19 c2424 c66 c2378 c2368 c117 c173 c2331 c2335 c2317 c218 c267 c2281 c2288 c2274 c2218 c279 c323 c2228 c2234 c2245 c2167 c376 c368 c2178 c2183 c2192 c2124 c478 c2131 c2135 c2143 c2093 c2078 c2068 c473 c2089 c2047 c2031 c2017 c518 c2039 c1981 c1974 c1918 c567 c623 c1989 c1996 c1938 c1931 c1867 c630 c668 c1946 c1884 c1833 c1878 c1830 c676 c725 c717 c1891 c1845 c1824 c1787 c1776 c736 c773 c777 c1796 c1768 c1717 c1734 c1725 c794 c784 c818 c829 c835 c1741 c1677 c1674 c1683 c842 c893 c879 c885 c1646 c1695 c1635 c1631 c1618 c943 c940 c932 c1591 c1588 c1581 c1567 c998 c990 c982 c1545 c1534 c1530 c1040 c1046 c1032 c1492 c1483 c1476 c1096 c1082 c1441 c1437 c1141 c1138 c1395 c1194 c1342 c1291
  have c2735 := derive51_2735 z c2518 c2467
  have c2736 := derive51_2736 z c2525 c2487 c2427 c80 c24 c132 c232 c2735 c20 c72 c124 c174 c224 c274 c280 c375 c480 c428 c368 c424
  have c2737 := derive51_2737 z c276 c325
  have c2738 := derive51_2738 z c2737 c375 c279 c480 c428 c424 c368 c274 c218 c167 c124 c66 c13 c24 c2530 c2476 c2425
  have c2739 := derive51_2739 z c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2727 c2723 c237 c284 c240 c242 c291 c344 c2729 c385 c2737 c231 c181 c198 c392 c493 c483 c536 c587 c531 c189 c139 c84 c2533 c2734 c79 c2738 c280 c329 c268 c217 c174 c118 c65 c26 c2736 c2526
  have c2740 := derive51_2740 z c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2723 c189 c139 c2558 c2727 c237 c284 c240 c242 c291 c344 c2729 c385 c2737 c231 c181 c131 c79 c34 c146 c86 c2739
  have c2741 := derive51_2741 z c2709 c2710 c2708 c742 c691 c640 c2719 c2558 c541 c2714 c2740 c147 c38 c2541 c2723 c2727 c240 c198 c189 c139 c237 c284 c242 c291 c344 c2729 c385 c2737 c231 c181 c131 c79 c34 c87 c2534 c2483 c2446 c2495 c2391 c27 c702 c392 c493 c483 c536 c587 c582 c531 c683 c280 c376 c329 c478 c323 c268 c368 c217 c473 c174 c518 c118 c567 c623 c65 c20 c630 c668 c2518 c2528 c2735 c676 c725 c717 c2478 c2424 c736 c773 c777 c2435 c2431 c2378 c2368 c794 c784 c818 c867 c829 c835 c2388 c2328 c2317 c842 c879 c923 c885 c2334 c2345 c2285 c2274 c2280 c2218 c891 c968 c1017 c943 c940 c932 c2292 c2241 c2237 c2226 c2167 c996 c990 c982 c2184 c2195 c2133 c2175 c2124 c2127 c1042 c1091 c1038 c1032 c1080 c2142 c2078 c2068 c1084 c1073 c1126 c2091 c2085 c2031 c2017 c1133 c1144 c1118 c1186 c1175 c2039 c2043 c1981 c1974 c1918 c1192 c1167 c1234 c1223 c1989 c1996 c1938 c1931 c1867 c1241 c1227 c1283 c1294 c1279 c1942 c1884 c1833 c1830 c1342 c1332 c1891 c1845 c1787 c1391 c1388 c1792 c1734 c1444 c1741 c1492 c1695 c1541 c1642
  have c2742 := derive51_2742 z c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2723 c2727 c284 c2558 c683 c189 c240 c139 c237 c198 c242 c291 c344 c392 c493 c2729 c483 c385 c536 c587 c531 c582 c2737 c231 c181 c131 c79 c34 c2740 c147 c702 c38 c87 c2541 c2534 c27 c2483 c2495 c2446 c2391 c2741 c375 c279 c2738 c480 c428 c2388 c468 c424 c2345 c517 c368 c2292 c2241 c573 c274 c629 c618 c218 c667 c679 c167 c723 c735 c732 c124 c768 c779 c793 c790 c66 c13 c817 c829 c840 c846 c2530 c2524 c882 c873 c892 c888 c2476 c2468 c2417 c918 c929 c941 c938 c983 c2437 c2377 c2374 c967 c979 c994 c2333 c2328 c2318 c1023 c1032 c1035 c1042 c1091 c2281 c2285 c2267 c1068 c1082 c1088 c2238 c2231 c2224 c1117 c1129 c2606 c1134 c1144 c2184 c2195 c2133 c2178 c2168 c1218 c1185 c1180 c1192 c2142 c2128 c2117 c1267 c1243 c1226 c1275 c1236 c2091 c2085 c2081 c2074 c1323 c1284 c1294 c2039 c2043 c2031 c2018 c1368 c1333 c1327 c1342 c1989 c1996 c1981 c1967 c1417 c1393 c1385 c1382 c1942 c1938 c1931 c1924 c1440 c1443 c1432 c1891 c1884 c1833 c1878 c1868 c1490 c1482 c1473 c1845 c1828 c1546 c1532 c1518 c1785 c1781 c1588 c1567 c1731 c1630
  have c2743 := derive51_2743 z c2709 c2710 c541 c2708 c742 c691 c640 c2714 c2719 c2558 c2723 c2727 c284 c333 c2742 c184 c195 c144 c95 c246 c292 c341 c393 c389 c495 c434
  have c2744 := derive51_2744 z c142 c2693
  have c2745 := derive51_2745 z c2720 c2744
  have c2746 := derive51_2746 z c2708 c742 c2709 c2710 c541 c2743 c633 c643 c584 c498 c533 c442 c490 c391 c434 c383 c348 c340 c292 c284 c233 c241 c2745
  have c2747 := derive51_2747 z c2745 c284 c333 c240 c434 c242 c389 c490 c291 c392 c441
  have c2748 := derive51_2748 z c633 c584 c533 c2747 c684 c733 c2744 c2745 c189 c139 c2558 c2746 c334 c383 c287 c290 c436 c439 c490 c487 c491 c441 c544 c482 c431 c395 c592 c330 c326 c291 c641 c635 c281 c380 c196 c248 c694 c231 c317 c367 c353 c791 c181 c274 c423 c146 c131 c79 c218 c468 c37 c86 c34 c167 c517 c529 c2545 c2533 c124 c573 c626 c2492 c66 c13 c618 c675 c2441 c24 c2530 c2524 c667 c2476 c2487 c2468 c2417 c723 c727 c2425 c2434 c2377 c2374 c768 c779 c785 c2383 c2395 c2331 c2335 c2318 c817 c829 c843 c840 c2346 c2281 c2267 c882 c873 c890 c896 c2291 c2288 c2224 c2230 c932 c918 c942 c938 c2234 c2245 c2168 c2176 c979 c988 c967 c991 c2183 c2192 c2117 c2137 c2125 c1033 c1044 c1030 c1023 c2141 c2074 c2077 c2084 c2095 c2033 c1092 c1076 c1086 c1068 c2018 c2028 c2042 c1141 c1125 c1134 c1117 c2606 c1978 c1967 c1985 c1991 c1194 c1183 c1177 c1218 c1931 c1924 c1943 c1939 c1235 c1242 c1232 c1279 c1267 c1881 c1868 c1889 c1896 c1288 c1330 c1831 c1838 c1817 c1842 c1334 c1383 c1376 c1788 c1780 c1436 c1733 c1726 c1484 c1533 c1634 c1687
  have c2749 := derive51_2749 z c633 c584 c533 c491 c438 c544 c481 c592 c526 c635 c575
  have c2750 := derive51_2750 z c526 c575
  have c2751 := derive51_2751 z c633 c584 c533 c384 c490 c487 c2749 c492 c541 c594 c635 c2750 c481 c431 c381 c331 c338 c288 c396 c392 c346 c2562 c502
  have c2752 := derive51_2752 z c2744 c2727 c545 c595
  have c2753 := derive51_2753 z c2745 c2744 c242 c246 c298 c196 c502
  have c2754 := derive51_2754 z c2745 c485 c2753 c288 c331 c376 c425
  have c2755 := derive51_2755 z c2745 c2746 c633 c684 c584 c533 c2747 c2748 c2751 c434 c337 c340 c2754 c2752 c2701 c745 c692
  have c2756 := derive51_2756 z c534 c483 c2746 c2702 c2701 c640 c596 c692 c644 c542 c443 c491 c440 c384 c333 c394 c290 c344
  have c2757 := derive51_2757 z c344 c392 c441
  have c2758 := derive51_2758 z c425 c527 c379 c330 c373 c418 c467
  have c2759 := derive51_2759 z c2472 c2468 c2522 c2509 c2459 c11 c2676 c58 c109 c210 c259 c315
  have c2760 := derive51_2760 z c2233 c2522 c2418 c2470 c2510 c2367 c2466 c2410 c5 c2359 c63 c2316 c2260 c2319 c110 c2209 c2273 c2277 c159 c215 c2230 c2220 c260 c2187 c2176 c2172 c2166 c365 c2134 c2125 c2118 c2067 c2110 c410 c2083 c2095 c2079 c2059 c459 c2046 c2037 c2026 c2019 c2016 c1960 c515 c519 c560 c1991 c1984 c1975 c1970 c1909 c571 c609 c621 c1933 c1945 c1927 c1923 c1866 c627 c665 c674 c1896 c1881 c1885 c1873 c1810 c1759 c1820 c726 c710 c721 c1831 c1838 c1770 c1716 c1780 c775 c759 c771 c1784 c1730 c1660 c1609 c1722 c824 c815 c827 c874 c1733 c1687 c1675 c1668 c860 c885 c882 c924 c1634 c1617 c1629 c909 c984 c932 c974 c980 c1583 c1580 c1566 c1569 c965 c1033 c1030 c1525 c1537 c1520 c1010 c1021 c1075 c1086 c1484 c1477 c1473 c1071 c1134 c1127 c1430 c1124 c1180 c1376 c1226 c1275
  have c2761 := derive51_2761 z c2172 c2168 c2221 c2260 c2215
  have c2762 := derive51_2762 z c1783 c1834
  have c2763 := derive51_2763 z c1926 c1930 c1979 c1973 c2067 c2018
  have c2764 := derive51_2764 z c2118 c2022 c2071 c2219 c2065 c2110 c2159
  have c2765 := derive51_2765 z c572 c568 c520 c516 c460
  have c2766 := derive51_2766 z c886 c937 c881 c830 c778 c774 c718 c667
  have c2767 := derive51_2767 z c980 c976 c924 c928
  have c2768 := derive51_2768 z c1342 c1391 c1444
  have c2769 := derive51_2769 z c1234 c1238 c1186 c1182
  have c2770 := derive51_2770 z c1538 c1534 c1581 c1587
  have c2771 := derive51_2771 z c1036 c1084 c1133 c1144 c1196 c1241 c1345 c1294 c1289 c2769 c1186 c1075 c1126
  have c2772 := derive51_2772 z c876 c777 c980 c2767 c917 c817 c868
  have c2773 := derive51_2773 z c1091 c1979 c1876 c1928 c1825 c1974 c1923 c2764 c2117 c2021 c2221 c2170 c2165 c2060 c2015 c1965 c1915 c1865 c1822 c1779 c1726 c1737 c1675 c1684 c1633 c1645 c1596 c1541 c2770 c1495 c1442 c1391 c2771 c1035 c2772 c925 c875 c1032 c978 c778 c829 c1082 c1088 c824 c1134 c1144 c1183 c918 c1192 c974 c1241 c1024 c1294 c1074 c1236 c1130 c1176
  have c2774 := derive51_2774 z c1091 c1035 c2772 c925 c875 c1032 c978 c778 c829 c1082 c1088 c824 c1134 c1144 c1183 c918 c1192 c974 c1241 c1024 c1294 c1074 c1236 c1130 c1176
  have c2775 := derive51_2775 z c1091 c2774 c1036 c2771 c1084 c1133 c1144 c1196 c1241 c1294 c1346 c1234 c1290
  have c2776 := derive51_2776 z c872 c921 c860 c809 c766 c710 c720 c670
  have c2777 := derive51_2777 z c925 c875 c977 c1026 c778 c829 c1128 c773 c824 c2776 c871 c967 c1068 c1072 c1020 c1016 c960 c866 c810 c759 c722 c716 c617 c660 c520 c571 c566
  have c2778 := derive51_2778 z c979 c924 c1025 c967 c1078 c1130 c1074
  have c2779 := derive51_2779 z c768 c820 c669 c872 c816 c760 c709
  have c2780 := derive51_2780 z c2778 c918 c927 c974 c1026 c1128 c2779 c870 c1068 c1072 c1022 c1009 c966 c910
  have c2781 := derive51_2781 z c2780 c817 c868 c917 c928 c1025 c1078 c1130 c1018 c1074
  have c2782 := derive51_2782 z c983 c1036 c1084 c1133 c725 c1186 c1237 c1181 c2777 c876 c777 c2781
  have c2786 := derive51_2786 z c1492 c1541 c1594 c1645 c1640 c1688 c1737 c1731 c1776
  have c2787 := derive51_2787 z c983 c1036 c1084 c1133 c1144 c1196 c1241 c1293 c1342 c1391 c2782 c1185 c1283 c2786 c2768 c1388 c1384 c1336 c1332 c1276 c1225
  have c2788 := derive51_2788 z c2772 c925 c875 c978 c778 c829 c773 c824 c922 c918 c872 c859 c816 c760 c720 c709 c618 c666 c519 c610 c559
  have c2789 := derive51_2789 z c2763 c725 c983 c2775 c1091 c1896 c1887 c1841 c1834 c2762 c1795 c1746 c1691 c2773 c2787 c1875
  have c2790 := derive51_2790 z c833 c575 c2410 c2516 c2359 c2371 c12 c2322 c64 c2267 c2279 c116 c2230 c166 c216 c2187 c2175 c266 c2134 c366 c2083 c2095 c2046 c1991 c2761 c2129 c2765 c628 c725 c2766 c885 c2788 c2076 c2025 c2037 c1988 c1945 c2789 c1933
  have c2791 := derive51_2791 z c6 c57 c115 c160 c209 c265 c310
  have c2792 := derive51_2792 z c2274 c2322 c2371 c2365
  have c2793 := derive51_2793 z c2076 c2025 c2037 c1988 c1933
  have c2794 := derive51_2794 z c2325 c2792 c2268 c2279 c2369 c2175 c2629 c2793 c2129 c2172 c2168 c2215 c2221
  have c2795 := derive51_2795 z c2233 c2325 c2187 c2134 c2083 c2046 c2794 c2228 c2277 c2175 c2217 c2793 c2129 c2123 c2080 c2037 c1984 c1933
  have c2796 := derive51_2796 z c2230 c2226 c2279 c2273 c2318
  have c2797 := derive51_2797 z c2228 c2279 c2792
  have c2798 := derive51_2798 z c2172 c2168 c2215 c2221
  have c2799 := derive51_2799 z c2175 c2268 c2369 c2629 c2798 c2129 c2076 c2025 c1988 c1945 c2789
  have c2800 := derive51_2800 z c1726 c1737 c1675 c1684 c1633 c1645 c1596 c2770 c1541 c1495
  have c2801 := derive51_2801 z c1896 c983 c1036 c1084 c1144 c1133 c1196 c1241 c1342 c1391 c2129 c2118 c2076 c2025 c2067 c1988 c2763 c1945 c1887 c1841 c1834 c2762 c1795 c1746 c1691 c2787 c1825 c1875 c1979 c1928 c2021 c1923 c2800 c1779 c1822 c1818 c1872 c1859 c1960 c1915
  have c2802 := derive51_2802 z c2475 c2746 c791 c844 c892 c941 c683 c371 c418 c478 c467 c575 c2648 c736 c833 c2645 c994 c1042 c1091 c2759 c2429 c2376 c2325 c2337 c2288 c2233 c2245 c2196 c2141 c2760 c2520 c2417 c2791 c12 c2515 c64 c2790 c116 c166 c216 c266 c366 c2765 c628 c725 c2766 c983 c885 c2775 c2788 c1036 c1084 c1133 c1144 c1196 c1241 c1342 c1391 c2796 c2187 c2795 c2134 c2083 c2095 c2046 c1991 c1896 c2797 c2277 c2175 c2799 c2267 c2217 c2371 c2320 c2315 c2801 c2127 c2171 c2123 c2210 c2165 c2080 c2073 c2115 c2037 c2026 c2065 c2015 c1984 c1975 c2022 c1972 c1945 c1929 c1917 c1841 c1887 c1876 c1834 c2762 c1825 c1795 c1746 c1691 c2800 c1779 c1822 c1818 c1871 c1865 c1910
  have c2803 := derive51_2803 z c1692 c2800 c1731 c1735 c1779 c1688 c1681 c1634 c1645 c1583 c1592 c1541 c1495 c1537 c1576 c1580 c1630 c1617 c1718 c1673
  have c2804 := derive51_2804 z c1391 c1442 c1491 c1547 c1592
  have c2805 := derive51_2805 z c1692 c2803 c1775 c1732 c1735 c1676 c1686 c1636 c1625 c1643 c1596 c1589 c1582 c1542 c1526 c1536 c1443 c1486
  have c2806 := derive51_2806 z c1698 c1740 c1684 c1633 c1644 c1596 c1590 c1542 c1534 c1443 c1483
  have c2807 := derive51_2807 z c1692 c1735 c1633 c2800 c2770 c1587 c1725 c1626
  have c2808 := derive51_2808 z c1743 c1692 c1794 c1893 c2786 c1842 c1784 c1542 c1495 c1643 c1490 c2807 c1737 c1686 c1681 c1634 c1780 c1776 c1537 c1576 c1580 c1630 c1617 c1724 c1767 c1830 c1823 c1886 c1876 c1868 c1934 c1944 c1917 c1983 c1992 c1977 c2043 c2035 c2093 c2090 c2196 c2140
  have c2809 := derive51_2809 z c2808 c1496 c1596 c1484 c1533
  have c2810 := derive51_2810 z c2804 c1397 c1341 c2806 c2805 c2786 c2768 c2809
  have c2811 := derive51_2811 z c1496 c1596 c1484 c1533
  have c2812 := derive51_2812 z c1876 c1925 c1937 c1988 c1981 c2044 c2034 c2026 c2092 c2083 c2075 c2141 c2131 c2176 c2245 c2225 c2288
  have c2813 := derive51_2813 z c1834 c2812 c1831 c1781 c1731 c1738 c1633 c2770 c1587 c1626
  have c2814 := derive51_2814 z c1782 c1736 c1726 c1686
  have c2815 := derive51_2815 z c1692 c1793 c1896 c1991 c2291 c1443 c2811 c1542 c1495 c1643 c1490 c2813 c2814 c1825 c1881 c1926 c1937 c1975 c1987 c2031 c2040 c2043 c2087 c2076 c2096 c2137 c2125 c2142 c2181 c2243 c2226 c2234 c2275 c2335
  have c2816 := derive51_2816 z c2291 c2810 c1834 c2804 c1397 c1341 c1692 c1743 c1793 c1848 c1896 c1890 c1942 c1991 c2815 c2768 c1492 c1541 c1594 c1645 c1640 c1688 c1738 c1725 c1781 c1826 c1875 c1938 c1931 c1984 c1976 c2025 c2044 c2033 c2081 c2085 c2092 c2137 c2126 c2141 c2190 c2175 c2288 c2284 c2276 c2337
  have c2817 := derive51_2817 z c2291 c2804 c1397 c1341 c2810 c1834 c2816 c1746 c1698 c1788 c1796 c1739 c1838 c1689 c1775 c1639 c1646 c1732 c1596 c1676 c1541 c1495 c1625 c2768 c1490 c1588
  have c2818 := derive51_2818 z c1686 c1636
  have c2819 := derive51_2819 z c2818 c1684 c1633
  have c2822 := derive51_2822 z c1547 c1589 c1539 c1489 c1496 c1446 c1391
  have c2823 := derive51_2823 z c1697 c1746 c1791 c1847 c1896 c1941 c1997 c2042 c2091 c2147 c2192
  have c2824 := derive51_2824 z c1998 c1944 c1940 c1888 c1990 c1875 c2040 c2046 c1931 c2096 c1976 c2025 c2141 c2194 c2088 c2245 c2189
  have c2825 := derive51_2825 z c2823 c1641 c1743 c1691 c1688 c1684 c1740 c1834 c1796 c1893 c1842 c2824 c1943 c1887 c1826 c1775 c1676 c2819 c1593 c2822
  have c2826 := derive51_2826 z c1739 c2814 c1686 c1775 c1732
  have c2827 := derive51_2827 z c1784 c1795 c1896 c1848 c1889 c1942 c1934 c1991 c1983 c2039 c2043 c2084 c2095 c2133 c2196
  have c2828 := derive51_2828 z c2291 c2817 c2823 c1691 c1743 c2827 c1796 c1838 c2825 c2826
  have c2829 := derive51_2829 z c2196 c2094 c2090 c2140
  have c2830 := derive51_2830 z c1675 c1778 c1576 c1580 c1629 c1623 c1668 c1773 c1818 c1867 c1930 c1923 c2025 c1968 c2017 c2077 c2073 c2129
  have c2831 := derive51_2831 z c1839 c1893 c1836 c1992 c1943 c2041 c1934 c1887 c1983 c1882 c1831 c2829 c2142 c2093 c2243 c2084 c2035 c2185 c2830 c1780 c1728 c1768 c1817 c1873 c1929 c1918 c1979
  have c2832 := derive51_2832 z c2762 c1839 c1893 c1733 c1836 c1685 c1645 c1634 c1592 c1541 c1583 c1495 c1537 c2831 c1944 c1888 c1832 c1725 c1776
  have c2833 := derive51_2833 z c1998 c1944 c1940 c1888 c1990 c1876 c2040 c2046 c1925 c2096 c1981 c2026 c2141 c2194 c2075 c2138
  have c2834 := derive51_2834 z c2762 c1789 c1839 c1836 c1733 c1893 c1842 c1795 c1742 c1691 c2804 c2832 c1687 c2833 c1992 c1943 c2041 c1934 c1887 c1983 c1882 c1831 c2829 c1730 c1726 c2142 c2093 c1780 c2243 c2084 c2035 c1767 c2185 c1823 c1868 c1929 c2763 c2026 c2127
  have c2835 := derive51_2835 z c1941 c1841 c1896
  have c2836 := derive51_2836 z c2376 c2380 c2429 c2423 c2468
  have c2837 := derive51_2837 z c2041 c1882 c1932 c1988 c1982 c2034 c2083 c2094 c2142 c2243 c2233 c2136 c2187 c2076 c2080 c2182 c2030 c2067 c2123 c2168 c2217 c2229 c2273 c2326 c2796 c2427 c2367
  have c2838 := derive51_2838 z c2233 c2837 c1876 c1925 c1988 c1981 c2026 c2083 c2075 c2131 c2187
  have c2840 := derive51_2840 z c2046 c2042 c2095 c2089 c2134
  have c2841 := derive51_2841 z c2095 c2044 c2090 c2138 c2187 c2181 c2226 c2275
  have c2842 := derive51_2842 z c2031 c2035 c1988 c1934
  have c2843 := derive51_2843 z c2475 c2227 c2325 c2429 c2378 c2472 c2468 c2373 c2522 c2459 c2416 c2360 c2629 c2320 c2266 c2218 c2210 c2159 c2119
  have c2844 := derive51_2844 z c2322 c2371 c2310 c2259 c2216 c2160 c2170 c2120
  have c2845 := derive51_2845 z c2125 c2175 c2842 c2077 c2843 c2326 c2279 c2228 c2427 c2274 c2223 c2844 c2417 c2522 c2470 c2510 c5 c63 c110 c159 c215 c260 c309
  have c2846 := derive51_2846 z c2417 c2319 c2522 c2470 c2466 c2410 c2359
  have c2847 := derive51_2847 z c12 c64 c116 c166 c216 c266 c316
  have c2848 := derive51_2848 z c2084 c2185 c2845 c2176 c2225 c2277 c2326 c2427 c2846 c2418 c2520 c2847 c2516 c2460 c2409 c2369 c2366 c2320
  have c2849 := derive51_2849 z c2233 c2848 c2033 c2083 c1934 c1987 c2838 c2136 c2187 c2131 c2026 c1981 c1931 c1881
  have c2851 := derive51_2851 z c2279 c2229 c2325 c2268 c2429 c2378 c2373
  have c2852 := derive51_2852 z c2475 c2229 c2325 c2429 c2378 c2472 c2468 c2373 c2522 c2272 c2459 c2629 c2416
  have c2853 := derive51_2853 z c2475 c2185 c2136 c2182 c2851 c2852 c2326 c2230 c2796 c2427 c2273 c2367
  have c2854 := derive51_2854 z c2225 c2277 c2326 c2427 c2846 c2418 c2795 c2520 c2847 c2516 c2409 c2369 c2366 c2320
  have c2855 := derive51_2855 z c2125 c1991 c426 c372 c2746 c791 c844 c892 c941 c683 c2418 c2844 c2520 c2077 c2118 c2122 c2847 c2031 c2035 c1981 c2172 c2073 c2109 c6 c1988 c2023 c2066 c57 c1883 c1945 c1973 c2010 c1959 c115 c1892 c1930 c1923 c1916 c160 c209 c1841 c1876 c1870 c1860 c1809 c265 c1837 c1825 c1820 c1766 c359 c1784 c1733 c1795 c1777 c1773 c1710 c1720 c422 c415 c1742 c1730 c1659 c1670 c478 c468 c460 c509 c1691 c1687 c1676 c1622 c1616 c1627 c2648 c517 c565 c569 c1645 c1634 c1579 c1568 c1560 c1585 c736 c610 c621 c627 c1592 c1541 c1526 c1537 c1517 c1509 c833 c2645 c671 c659 c726 c1475 c1495 c1484 c1435 c1469 c994 c722 c715 c775 c2804 c1442 c1423 c1427 c768 c760 c809 c1373 c1385 c1381 c817 c828 c865 c869 c1323 c1339 c1331 c886 c876 c927 c921 c1273 c1296 c1281 c983 c977 c1238 c1223 c1035 c1032 c1180 c1082
  have c2856 := derive51_2856 z c2176 c426 c372 c2326 c2279 c2228 c2427 c2223 c2274 c2855 c2417 c2522 c2470 c2510 c5 c63 c110 c159 c215 c260 c309
  have c2857 := derive51_2857 z c426 c329 c2533 c2746 c791 c844 c892 c683 c323 c273 c223 c173 c123 c71 c19 c26 c2530 c2475 c2487 c2438 c2383 c2395 c2346 c2291 c2802 c372 c2836 c2337 c2284 c2233 c2245 c2196 c2141 c2840 c2841 c2093 c2849 c2853 c2187 c2083 c2854 c2176 c2125 c2856 c2227 c2325 c2843 c2429 c2378 c2077 c2472 c2468 c2373 c2031 c2035 c1981 c2522 c1988 c2509 c2459 c1883 c11 c2416 c2676 c58 c2360 c2629 c159 c2320 c2266 c210 c2218 c2210 c259 c2167 c2121 c360 c2073 c2116 c409 c421 c2023 c2060 c465 c510 c477 c474 c1973 c2009 c521 c559 c576 c1930 c1923 c1966 c571 c622 c615 c660 c625 c1876 c1910 c678 c668 c709 c726 c1837 c1825 c1870 c1859 c736 c717 c769 c765 c775 c1784 c1733 c1816 c1822 c833 c2645 c824 c827 c810 c1760 c1779 c1768 c874 c885 c882 c859 c1709 c1726 c1675 c1717 c924 c984 c932 c915 c1669 c1666 c1687 c980 c974 c1033 c960 c1627 c1623 c1573 c1610 c1634 c1026 c1009 c1021 c1065 c1580 c1559 c1086 c1075 c1072 c1110 c1526 c1522 c1134 c1183 c1128 c1118 c1159 c1475 c1468 c1176 c1219 c1429 c1236 c1277 c1376
  have c2858 := derive51_2858 z c37 c287 c281 c231 c181 c131 c79 c86 c34 c2533 c2545 c2496 c2441 c2758 c426 c329 c2857 c368 c417 c473 c477 c529
  have c2859 := derive51_2859 z c326 c375
  have c2860 := derive51_2860 z c287 c2859 c534 c2746 c586 c2636 c2858
  have c2861 := derive51_2861 z c2533 c2859 c329 c425 c526 c2635 c582 c530 c478 c324 c632 c518 c268 c567 c623 c217 c668 c679 c174 c717 c729 c118 c773 c785 c782 c65 c20 c818 c867 c829 c843 c840 c26 c2518 c2735 c879 c923 c896 c890 c2526 c932 c938 c968 c942 c984 c2475 c2487 c979 c1029 c1017 c991 c1033 c1044 c2438 c2424 c2427 c1082 c1085 c1073 c1092 c2383 c2395 c2368 c2378 c1138 c1143 c1132 c1118 c2346 c2317 c2331 c2335 c2281 c1184 c1194 c1167 c1179 c2291 c2288 c2274 c2234 c1233 c1242 c1230 c1223 c2245 c2228 c2218 c2183 c1293 c1276 c1286 c1268 c2192 c2167 c2178 c1325 c1334 c1344 c1317 c2141 c2124 c2135 c2131 c1385 c1392 c1441 c1373 c1377 c2078 c2068 c2093 c2089 c1435 c1418 c1429 c2031 c2017 c2046 c2039 c1493 c1490 c1467 c1482 c1532 c1988 c1974 c1981 c1548 c1540 c1523 c1582 c1934 c1883 c1928 c1918 c1596 c1590 c1568 c1638 c1878 c1632 c1617 c1831 c1726 c1680
  have c2862 := derive51_2862 z c2745 c2755 c2756 c534 c2744 c189 c139 c2558 c2746 c334 c287 c290 c2757 c341 c291 c394 c196 c248 c491 c435 c353 c544 c146 c641 c37 c694 c791 c2859 c281 c231 c181 c131 c79 c86 c34 c2533 c2545 c2496 c2441 c2860 c585 c684 c733 c2861 c637 c426 c379 c330 c581 c632 c528 c373 c318 c418 c267 c523 c224 c568 c617 c168 c673 c680 c117 c718 c767 c726 c72 c14 c786 c775 c24 c2517 c2528 c844 c834 c827 c823 c2474 c2418 c2485 c2481 c892 c883 c879 c868 c2367 c2428 c2438 c941 c935 c932 c917 c973 c2378 c2384 c2395 c2333 c993 c990 c982 c1018 c1029 c2324 c2330 c2342 c1040 c1046 c1067 c1082 c1088 c2268 c2276 c2287 c2291 c1092 c1130 c1123 c1138 c1183 c2217 c2225 c2245 c2234 c1141 c1176 c1168 c2174 c2177 c2185 c2192 c1194 c1236 c1225 c1217 c2128 c2118 c2067 c2135 c2141 c1242 c1284 c1277 c1273 c2081 c2024 c2093 c2089 c1291 c1333 c1344 c1329 c1318 c2031 c1978 c1968 c2046 c2039 c1392 c1441 c1385 c1382 c1367 c1988 c1917 c1992 c1438 c1432 c1423 c1934 c1883 c1880 c1941 c1494 c1484 c1479 c1468 c1837 c1895 c1542 c1529 c1784 c1733 c1842 c1591 c1585 c1791 c1692 c1690
  have c2863 := derive51_2863 z c2744 c296 c398 c198 c97
  have c2864 := derive51_2864 z c393 c2753 c291 c248
  have c2865 := derive51_2865 z c2755 c534 c483 c2745 c2862 c384 c440 c437 c441 c2864 c398 c246 c288 c292 c238 c275 c376 c331
  have c2866 := derive51_2866 z c2755 c534 c483 c2745 c2865 c284 c333 c389 c440 c441
  have c2867 := derive51_2867 z c591 c542
  have c2868 := derive51_2868 z c2755 c2745 c2746 c2756 c2866 c2867 c545 c598 c642 c589 c743 c683
  have c2869 := derive51_2869 z c333 c436 c238 c287 c281 c326 c431 c476 c525 c581
  have c2870 := derive51_2870 z c2868 c2755 c2745 c2744 c542 c546 c590 c2705 c539 c598 c652 c637 c489 c446 c196 c496 c242 c343 c2869 c438 c386 c426 c475 c576 c531
  have c2871 := derive51_2871 z c539 c489 c548 c637 c588 c576 c525 c482 c436 c426 c386 c375 c284 c338 c396 c442 c497 c343
  have c2872 := derive51_2872 z c489 c341 c396 c497 c438 c343 c386 c426 c475 c531
  have c2873 := derive51_2873 z c442 c446 c496 c98
  have c2874 := derive51_2874 z c2870 c2868 c2755 c2744 c2745 c189 c139 c539 c548 c489 c246 c2871 c587 c2873 c341 c2872 c292 c384 c333 c198 c287 c238 c45 c226 c147 c175 c87 c132 c74 c21 c32 c2532 c2698 c2476 c2425
  have c2875 := derive51_2875 z c2746 c2870 c2874 c591 c2703 c2701 c692
  have c2876 := derive51_2876 z c2875 c2868 c2755 c2745 c2744 c2558 c541 c491 c590 c640 c593 c147 c448 c95 c392 c246 c341
  have c2877 := derive51_2877 z c488 c436 c476 c525 c581
  have c2878 := derive51_2878 z c2875 c2876 c492 c441 c2755 c2868 c539 c2705 c2744 c2745 c189 c139 c2558 c2746 c547 c590 c598 c642 c246 c684 c637 c146 c97 c691 c733 c37 c198 c347 c792 c240 c393 c841 c2877 c383 c486 c288 c337 c276 c331 c225 c376 c182 c481 c126 c581 c73 c84 c631 c28 c34 c676 c725 c2526 c2545 c2534 c785 c781 c2475 c2492 c2483 c837 c826 c875 c2435 c2432 c2441 c893 c890 c931 c2389 c2393 c2376 c2325 c948 c940 c976 c1025 c2339 c2346 c2288 c996 c990 c1037 c2282 c2292 c2241 c2234 c1042 c1091 c1088 c1081 c2226 c2183 c2195 c1134 c1144 c1183 c1126 c2175 c2142 c1192 c1175 c2132 c2135 c2091 c1241 c1231 c1235 c2076 c2025 c2086 c1276 c1293 c1290 c2036 c1982 c2043 c1337 c1325 c1346 c1989 c1926 c1997 c1388 c1381 c1392 c1441 c1946 c1939 c1886 c1875 c1896 c1434 c1426 c1838 c1841 c1494 c1475 c1784 c1733 c1795 c1542 c1535 c1634 c1742 c1643
  have c2879 := derive51_2879 z c2868 c2875 c2876 c492 c441 c2878 c543 c398 c2753 c291 c248
  have c2880 := derive51_2880 z c398 c248 c342
  have c2881 := derive51_2881 z c2744 c195 c2880 c393 c342 c245 c2724 c284 c333
  have c2882 := derive51_2882 z c2744 c195 c441 c2880 c2881 c395 c292 c246 c233 c334 c289
  have c2883 := derive51_2883 z c2882 c2744 c195 c292 c392 c246 c448 c233 c296
  have c2884 := derive51_2884 z c2882 c2744 c195 c445 c342 c394 c389 c245 c284 c2724
  have c2885 := derive51_2885 z c2744 c195 c2883 c2884 c341 c246 c295 c298 c289 c443 c334 c383
  have c2886 := derive51_2886 z c2744 c195 c2558 c2882 c2885 c95 c248 c144 c147 c184 c233 c296 c289 c397 c334 c443 c383
  have c2887 := derive51_2887 z c2879 c2886 c2744 c195 c2558 c2746 c95 c248 c144 c147 c184 c802 c2723 c233 c548 c296 c289 c342 c334 c391 c383 c496 c484 c533 c589 c2705 c683 c642 c743
  have c2888 := derive51_2888 z c2887 c2879 c2886 c2744 c195 c2746 c341 c391 c246 c298 c2712 c295 c444 c289 c334 c439 c484 c533 c545 c589 c2705 c683 c642 c743
  have c2889 := derive51_2889 z c2879 c2886 c2744 c195 c2888 c442 c342 c394 c245 c2724 c284 c389 c434 c483 c495 c539 c633 c584
  have c2890 := derive51_2890 z c2558 c2744 c2879 c195 c2887 c2889 c292 c246 c183 c233 c140 c296 c92 c147
  have c2891 := derive51_2891 z c2890 c2557 c192 c2693 c93 c247 c244 c2746 c239 c296 c290 c138 c134 c2702 c98 c340 c188 c346 c396 c175 c231 c441 c2737 c2867 c494 c388 c434
  have c2892 := derive51_2892 z c2890 c244 c247 c2891 c284 c345 c333 c396 c389 c442 c434 c483 c491 c539 c633 c584
  have c2893 := derive51_2893 z c2890 c2892 c191 c2557 c90 c145 c294 c297 c290 c184 c188 c340 c238 c139 c225 c94 c281 c253 c326 c2859 c346 c387 c431 c392 c443 c2751 c476 c438 c536 c494 c2756 c591 c542
  have c2894 := derive51_2894 z c2890 c2557 c2746 c2892 c297 c191 c294 c90 c145 c2893 c234 c289 c140 c345 c334 c82 c395 c383 c439 c29 c40 c446 c484 c2546 c2540 c492 c533 c2492 c2484 c2433 c541 c593 c2441 c2393 c589 c2701 c2390 c683 c792 c739 c2344 c2334 c841 c784 c833 c2283 c2294 c889 c893 c2240 c2246 c934 c983 c945 c2184 c2192 c1046 c995 c2133 c2141 c1092 c1039 c2093 c2090 c1141 c1084 c2044 c2034 c1133 c1994 c1983 c1193 c1189 c1946 c1940 c1245 c1234 c1283 c1892 c1884 c1295 c1339 c1346 c1841 c1833 c1384 c1392 c1441 c1790 c1793 c1433 c1734 c1744 c1493 c1489 c1683 c1545 c1646
  have c2895 := derive51_2895 z c2890 c2894 c292 c241
  have c2896 := derive51_2896 z c176 c225
  have c2897 := derive51_2897 z c1939 c1984
  have c2919 := derive51_2919 z c2746 c791 c844 c892 c2645 c736 c834 c787 c2648 c883 c936 c731 c782 c576 c880 c678 c876 c830 c817 c774 c718
  have c2921 := derive51_2921 z c1746 c1784 c1688 c1837 c1876 c1831 c1781 c1731
  have c2927 := derive51_2927 z c1933 c1981 c1880 c1876 c1930 c1917 c1973 c2018 c2067 c2079 c2123 c2176 c2168 c2277 c2217
  have c2929 := derive51_2929 z c1818 c1822 c1872 c1859 c1915 c1960
  have c2930 := derive51_2930 z c1872 c1820 c1860 c1965 c1909
  have c2931 := derive51_2931 z c2060 c2109 c2169 c2165 c2221
  have c2932 := derive51_2932 z c726 c2766 c627
  have c2933 := derive51_2933 z c886 c937 c881 c2932 c725 c828 c628 c679 c623 c674 c768 c772 c722 c709 c666 c610 c570 c468 c2640 c369
  have c2935 := derive51_2935 z c2169 c2267 c2372 c2320 c2316 c2260 c2209
  have c2940 := derive51_2940 z c1294 c1346 c1234 c1290
  have c2941 := derive51_2941 z c1196 c1392 c2940 c1241 c1344 c1144 c1190 c1284 c1340 c1390 c2809 c1825 c2803
  have c2942 := derive51_2942 z c1196 c1242 c1343 c1144 c1190 c1139 c1238 c1287 c1226 c1175 c1132 c1086 c1076 c2771
  have c2947 := derive51_2947 z c1026 c975 c935 c932 c886
  have c2955 := derive51_2955 z c1934 c1983
  have c2958 := derive51_2958 z c98 c2248 c2296 c2194 c2342 c2234 c2138 c2134 c2290 c2086 c2126 c2175 c2231 c2276 c2337 c2325 c2388 c2381 c2434 c2426 c2483 c2475 c2698
  have c2965 := derive51_2965 z c291 c28 c80 c132 c182 c238 c232 c284 c344 c333 c392 c2478 c2518 c13 c2730 c385 c326 c330 c280 c382 c317 c438 c432 c373 c484 c418 c467 c533 c530 c634 c586
  have c2966 := derive51_2966 z c2965 c2526
  have c2967 := derive51_2967 z c32 c2530 c2966
  have c2968 := derive51_2968 z c333 c14 c65 c123 c168 c217 c280 c273 c326 c2859 c318 c386 c438 c367 c483 c494 c423 c427 c546 c479 c532 c535 c588 c634
  have c2969 := derive51_2969 z c634 c2425 c417 c467 c322 c371 c310 c365 c259 c410 c216 c459 c515 c160 c519 c560 c109 c577 c571 c609 c621 c64 c630 c665 c672 c710 c6 c676 c725 c686 c718 c759 c2509 c734 c778 c767 c819 c815 c2466 c2472 c794 c783 c826 c875 c871 c860 c909 c2410 c2418 c842 c836 c924 c965 c1010 c2359 c2379 c2367 c891 c884 c1059 c2319 c2326 c2316 c933 c944 c927 c2270 c2275 c2287 c2260 c2209 c996 c982 c974 c985 c2227 c2223 c2183 c2166 c1038 c1024 c1032 c2173 c2180 c2120 c2110 c1084 c1074 c1080 c2137 c2126 c2077 c2070 c2059 c2016 c1133 c1130 c1115 c1122 c2084 c2033 c2027 c2023 c1960 c1186 c1175 c1160 c1168 c1217 c2045 c1996 c1985 c1981 c1973 c1909 c1920 c1866 c1234 c1283 c1209 c1228 c1280 c1938 c1931 c1873 c1880 c1810 c1265 c1269 c1336 c1325 c1884 c1830 c1820 c1759 c1321 c1310 c1374 c1833 c1775 c1787 c1770 c1716 c1377 c1359 c1415 c1424 c1734 c1723 c1670 c1727 c1660 c1609 c1471 c1680 c1572 c1626
  have c2970 := derive51_2970 z c2368 c2272 c2321 c2470 c2315 c2629 c2465 c2510 c5 c63 c110 c159 c215 c260
  have c2971 := derive51_2971 z c2229 c634 c2086 c2131 c2075 c2033 c2178 c2173 c2224 c2970 c2367 c2271 c2472 c2420 c2416 c2676 c2360 c265 c2266 c315 c2210 c360 c2159 c465 c2116 c2122 c521 c510 c2060 c2068 c577 c571 c559 c2009 c2029 c2017 c630 c624 c615 c660 c1966 c1969 c1987 c1976 c676 c725 c686 c671 c721 c709 c1910 c1920 c1927 c1934 c734 c774 c777 c824 c765 c1870 c1859 c1877 c1895 c1883 c794 c783 c835 c832 c882 c874 c810 c859 c1823 c1816 c1835 c1831 c1842 c842 c888 c924 c915 c1770 c1760 c1788 c1781 c1791 c891 c934 c983 c944 c930 c960 c971 c1723 c1730 c1709 c1734 c1745 c980 c992 c1025 c1021 c1680 c1672 c1683 c1692 c1036 c1041 c1077 c1074 c1625 c1637 c1618 c1567 c1641 c1084 c1094 c1135 c1130 c1584 c1595 c1142 c1191 c1186 c1533 c1530 c1542 c1244 c1487 c1491 c1292 c1341 c1445
  have c2972 := derive51_2972 z c2229 c2971 c2126 c2180 c2223 c2317 c2268
  have c2973 := derive51_2973 z c1837 c1786 c2700
  have c2974 := derive51_2974 z c933 c887 c836 c831 c780 c728 c724
  have c2975 := derive51_2975 z c2974 c884 c940
  have c2976 := derive51_2976 z c884 c888 c836 c776 c832
  have c2978 := derive51_2978 z c1773 c1818 c1867
  have c2979 := derive51_2979 z c1730 c2978 c1726 c1779
  have c2980 := derive51_2980 z c1526 c1537 c1475 c1484 c1445 c1433 c1392 c1341 c1295 c1244 c1290 c1338 c1387 c1381
  have c2981 := derive51_2981 z c1491 c1779 c1728 c1676 c1723 c1625 c2980 c1535 c1531 c1579 c1488 c1481 c1618 c1445 c1434 c1573 c1392 c1341 c1383 c1523 c1295 c1473 c1337 c1423 c1380
  have c2982 := derive51_2982 z c1184 c1188 c1136 c1132
  have c2983 := derive51_2983 z c1484 c1488 c1537 c1531 c1576
  have c2984 := derive51_2984 z c1491 c825 c875 c728 c779 c670 c774 c610 c666 c716 c766 c822 c868 c928 c976 c1025 c986 c1034 c1083 c1094 c1146 c1191 c2981 c1675 c2982 c1244 c2983 c1292 c1341 c1445
  have c2985 := derive51_2985 z c1484 c1488 c2983 c1537 c1625 c1531
  have c2988 := derive51_2988 z c1871 c1822 c1810 c1759 c1716
  have c2989 := derive51_2989 z c1038 c1034 c986 c982 c926
  have c2990 := derive51_2990 z c986 c1037 c930 c981 c874 c878
  have c2991 := derive51_2991 z c1041 c1826 c1927 c2979 c1687 c1634 c1583 c1595 c1546 c1491 c2984 c826 c727 c718 c767 c2985 c1445 c1392 c1341 c2989 c1094 c1142 c1191 c1244 c2612 c2990 c1083 c985 c2982 c1136 c1025 c1076
  have c2992 := derive51_2992 z c2118 c2067 c1972 c1968 c2021 c2931 c2015
  have c2993 := derive51_2993 z c2125 c2118 c2079 c2026 c1975 c1987 c1938 c1895 c1883 c1842 c1791 c2992 c1929 c1876 c1825 c1837 c1788 c1733 c1745 c1696 c2991 c1641
  have c2994 := derive51_2994 z c1883 c1876 c1825 c1837 c1788 c1733 c1745 c1696 c2991 c1641
  have c2995 := derive51_2995 z c1041 c1034 c1083 c985 c1094 c1146 c1191 c1244 c2612 c2982 c1136 c1025 c1076
  have c2996 := derive51_2996 z c1622 c1618 c1671 c1710 c1665
  have c2997 := derive51_2997 z c1142 c1191 c2980
  have c2998 := derive51_2998 z c1041 c2115 c2122 c2079 c2068 c2026 c1975 c2017 c1987 c1938 c1895 c1883 c1842 c1791 c2994 c1929 c1923 c1971 c1873 c1880 c2010 c1837 c1826 c1965 c1784 c1733 c1775 c1915 c1865 c1745 c1696 c1815 c1822 c1641 c1772 c1729 c1717 c1687 c1676 c1634 c1625 c1583 c1595 c1546 c1491 c2985 c1445 c1392 c1341 c2995 c986 c2996 c1579 c2997 c1094 c1038 c2989 c982 c875
  have c2999 := derive51_2999 z c2217 c2125 c516 c522 c568 c578 c617 c626 c675 c686 c738 c794 c783 c842 c891 c2975 c996 c2976 c934 c944 c835 c2993 c2171 c2998 c2165 c2210 c2259
  have c3000 := derive51_3000 z c260 c209 c166 c110 c57 c12 c2510
  have c3001 := derive51_3001 z c522 c518 c470 c410 c466
  have c3002 := derive51_3002 z c470 c521 c2999
  have c3003 := derive51_3003 z c2210 c2259
  have c3004 := derive51_3004 z c1642 c1743 c1687 c1634 c1583 c1595 c1537 c1546 c1484 c1491 c1445
  have c3005 := derive51_3005 z c1788 c1784 c1776 c1837
  have c3006 := derive51_3006 z c1625 c1675 c3005 c1745 c2973 c1692 c1641 c1733 c3004 c1687 c1582 c1583 c1595 c1546 c1491 c2985 c1445
  have c3007 := derive51_3007 z c1883 c3006 c1676 c1725 c1788 c2700 c1826 c1745 c2973 c1927 c1692 c1641 c1733 c1777 c1918 c3004 c1638 c1867 c1576 c1580 c1768 c1629 c1717 c1623
  have c3008 := derive51_3008 z c1791 c1883 c1745 c2973 c1692 c1641 c1685 c1733 c1835 c1631 c1638 c1682 c1584 c1595 c1533 c1542 c1491 c1445 c1487 c1530 c1526 c1580 c1567 c1623 c1668 c1729 c1826 c2979 c1927
  have c3009 := derive51_3009 z c1883 c3008 c1784 c3005 c1736 c1682
  have c3010 := derive51_3010 z c1788 c1784 c1837 c1876 c1831
  have c3011 := derive51_3011 z c2171 c3003 c2165 c2122 c2079 c2068 c2026 c1975 c2017 c1987 c1938 c1895 c1883 c1842 c1791 c3007 c3009 c3010 c2973 c1733 c1835 c1681 c1726 c1775
  have c3012 := derive51_3012 z c2217 c2125 c3011 c2118 c2079 c2026 c1975 c1987 c2992 c1938 c1929 c1895 c1883 c1876 c1825 c1842 c1837 c1788 c2979 c1791 c1733 c1745 c3006 c1696 c1687 c1638 c1641 c1583 c1595 c1546 c1491 c2985 c1445
  have c3013 := derive51_3013 z c1668 c1717
  have c3014 := derive51_3014 z c1038 c2989 c982 c875
  have c3015 := derive51_3015 z c1041 c2995 c986 c3014 c1094 c1084 c1037 c1142 c1191 c1133 c981 c1032 c1244 c1186 c1130 c1126 c1080 c1067 c1024 c968 c928 c917 c826 c2990 c818 c727 c767
  have c3016 := derive51_3016 z c1341 c1292 c1241 c1198 c1142
  have c3017 := derive51_3017 z c934 c3015 c835
  have c3018 := derive51_3018 z c783 c1041 c3016 c943 c3017 c933 c2974 c836 c668 c780 c717
  have c3019 := derive51_3019 z c368 c417 c2317 c2319 c2368 c2470 c3000 c316 c3001 c578 c3002 c567 c3012 c626 c675 c686 c738 c794 c783 c842 c891 c2976 c944 c992 c3018
  have c3020 := derive51_3020 z c1041 c3016 c991 c945 c892 c3017 c783 c577 c675 c3018 c2974 c617
  have c3021 := derive51_3021 z c2470 c2368 c2420 c2416 c2650
  have c3028 := derive51_3028 z c1726 c1775
  have c3032 := derive51_3032 z c1876 c1925 c2026 c1981
  have c3035 := derive51_3035 z c1938 c1882
  have c3036 := derive51_3036 z c1926 c1879 c1975 c2079 c2028 c2121 c2023 c2160 c1918 c2115 c1972 c2065 c2015
  have c3037 := derive51_3037 z c1929 c1976 c1923 c2077 c1968 c2017
  have c3038 := derive51_3038 z c2030 c2026 c2073 c2079
  have c3039 := derive51_3039 z c3032 c3036 c1880 c3037
  have c3040 := derive51_3040 z c1883 c1837 c1784 c1733 c1791 c1976 c2077 c2068 c2017 c3007 c3028 c3009 c1681
  have c3041 := derive51_3041 z c1768 c1772 c1821 c1815 c1860
  have c3042 := derive51_3042 z c1791 c1883 c1837 c1784 c1733 c1696 c1745 c1641 c3040 c1875 c1877 c1975 c1826 c2079 c2028 c1775 c2121 c2023 c2160 c2115 c2065 c2015 c1965 c1972 c1867 c3041 c1729 c1687 c1634 c1583 c1595 c1546 c1491 c2985 c1445
  have c3044 := derive51_3044 z c2275 c2183 c368 c417 c2176 c2227 c2137 c2125 c2084 c2033 c2045 c1996 c1941 c3019 c2218 c2167 c3021 c2472 c3000 c2367 c316 c2321 c2270 c3001 c2265 c578 c626 c675 c686 c3038 c1987 c1934 c1883 c1895 c1846 c3039 c3042 c738 c783 c794 c846 c891 c2976 c944 c3020 c992
  have c3045 := derive51_3045 z c2317 c2268
  have c3046 := derive51_3046 z c2183 c525 c321 c368 c417 c2377 c2275 c3044 c2229 c3045 c2223 c2970 c2180 c2367 c2137 c2472 c2420 c2084 c2033 c2676 c2045 c1996 c265 c1941 c315 c360 c409 c469 c2972
  have c3047 := derive51_3047 z c2241 c2333 c168 c321 c2425 c2285 c2234 c2183 c2195 c2146 c2091 c3046 c2328 c2379 c2374 c2422 c2472 c2459 c2515 c6 c2791 c57 c316 c115 c260 c209
  have c3048 := derive51_3048 z c324 c368 c2524 c20 c2476 c2425 c2531 c2333 c2383 c2436 c2533 c28 c130 c86 c126 c82 c35 c2557 c38 c2744 c2890 c146 c2561 c2541 c2552 c140 c2446 c2495 c2745 c196 c182 c2391 c246 c238 c232 c2296 c2345 c291 c284 c330 c2859 c2757 c344 c333 c386 c428 c392 c434 c483 c476 c494 c546 c525 c536 c2867 c588 c696 c644 c741 c3047 c2287 c2330 c2326 c2379 c2373 c2418
  have c3050 := derive51_3050 z c546 c597 c2886 c492 c2745 c441 c393 c246 c390 c2757
  have c3051 := derive51_3051 z c2744 c147 c2558 c92 c2890 c639 c583 c537 c484 c433 c3050 c592 c543 c495 c2727 c2723 c442 c393 c284 c246 c385 c292 c195 c189 c237 c87 c2737 c231 c2534 c32 c28 c181 c2483 c2528 c2968 c2384 c2472 c2468 c20 c2420 c72 c2460 c124 c2509 c2676 c174 c11 c221 c274 c3048 c58 c280 c322 c109 c259 c210
  have c3052 := derive51_3052 z c484 c433 c2890 c696 c2744 c45 c147 c2558 c38 c2541 c92 c591 c641 c543 c494 c748 c689 c444 c396 c734 c783 c342 c795 c846 c839 c291 c892 c884 c933 c245 c196 c941 c993 c184 c989 c1048 c88 c1034 c1083 c30 c2533 c1095 c1146 c2490 c2493 c1139 c1192 c2434 c2383 c2444 c2612 c1233 c1241 c2397 c2346 c1293 c1289 c2340 c2292 c2241 c1348 c1334 c2284 c1395 c1383 c2233 c1446 c1439 c2193 c2190 c1492 c1541 c1484 c2144 c2134 c1533 c2097 c2083 c1593 c1589 c2040 c2046 c1648 c1634 c1984 c1992 c1683 c1695 c1933 c1746 c1792 c1893
  have c3053 := derive51_3053 z c583 c2890 c696 c2744 c484 c433 c3052 c546 c595 c2886 c491 c2745 c196 c396 c246 c291
  have c3054 := derive51_3054 z c2890 c696 c2744 c45 c583 c3053 c540 c2867 c493 c2886 c448 c2745 c196 c392 c246 c291
  have c3055 := derive51_3055 z c3054 c584 c533 c2890 c636 c696 c2744 c45 c147 c2558 c38 c2541 c92 c196 c189 c2747 c291 c87 c238 c2752 c2757 c340 c288 c434 c396 c225 c487 c491 c438 c182 c544 c481 c126 c641 c526 c73 c28 c748 c690 c631 c34 c2526 c740 c676 c2534 c2475 c790 c796 c725 c2483 c2495 c2432 c846 c781 c2446 c2391 c2435 c2376 c891 c826 c837 c2386 c2325 c875 c887 c2339 c2343 c2282 c931 c976 c943 c940 c2296 c2242 c2289 c2236 c2226 c987 c1025 c996 c2191 c2186 c2175 c1037 c1081 c1042 c2143 c2139 c2132 c1093 c1126 c1088 c2097 c2089 c2076 c1175 c1134 c1144 c2046 c2039 c2025 c1183 c1192 c1992 c1941 c1988 c1982 c1243 c1231 c1235 c1934 c1883 c1926 c1276 c1287 c1293 c1895 c1846 c1875 c1832 c1337 c1325 c1348 c1791 c1835 c1786 c1390 c1381 c1739 c1743 c1446 c1426 c1437 c1696 c1487 c1642 c1543
  have c3056 := derive51_3056 z c2744 c195 c2886 c292 c2867 c341 c2881 c496
  have c3057 := derive51_3057 z c3054 c584 c533 c2890 c696 c3056 c2745 c3055
  have c3058 := derive51_3058 z c2744 c45 c147 c2558 c92 c242 c246 c196 c140 c183
  have c3059 := derive51_3059 z c2744 c2745 c140 c183
  have c3060 := derive51_3060 z c2744 c195 c2886 c2724 c292 c546 c284 c341 c2881 c592 c333 c389 c495 c434
  have c3061 := derive51_3061 z c3058 c2744 c2890 c3057 c693 c639 c583 c45 c147 c2558 c92 c3059 c3060 c196 c291 c540 c493 c597 c396 c543 c2721 c489
  have c3062 := derive51_3062 z c2737 c2480 c2476 c2530 c2517 c19 c66 c117 c173 c218 c279 c267 c323 c376 c368 c417 c477
  have c3063 := derive51_3063 z c375 c322 c2425 c428 c371 c418 c525 c310 c259 c216 c160 c109 c64 c6 c2509 c2472 c2418 c2367 c2379 c2330 c2275 c2287 c2238 c2183 c2195 c2146 c2091 c2969
  have c3064 := derive51_3064 z c45 c2558 c2744 c2890 c147 c92 c38 c2541 c3058 c3057 c693 c639 c583 c3059 c3060 c196 c189 c291 c87 c3061 c484 c433 c3050 c396 c592 c543 c644 c442 c535 c2727 c741 c343 c237 c385 c2737 c231 c181 c131 c79 c27 c34 c2538 c2483 c2495 c2446 c2391 c3062 c2967 c2437 c2528 c2425 c2384 c2968 c2333 c2345 c20 c2523 c2296 c2241 c72 c124 c174 c224 c274 c3048 c280 c322 c375 c3063 c424 c427 c372 c474 c2750 c526 c309 c359 c266 c210 c415 c460 c159 c509 c521 c116 c572 c565 c610 c58 c628 c618 c659 c5 c686 c676 c667 c715 c719 c760 c2516 c734 c783 c725 c771 c777 c821 c809 c2470 c2460 c794 c846 c832 c835 c874 c865 c3051 c2409 c891 c888 c882 c930 c924 c910 c2377 c2373 c2323 c2366 c944 c934 c976 c971 c959 c1015 c2330 c2310 c992 c1041 c983 c1036 c1025 c1022 c1060 c2276 c2287 c2259 c2270 c1094 c1084 c1068 c1117 c1078 c1109 c2225 c2234 c2183 c2222 c2216 c1142 c1133 c1126 c1165 c1210 c2195 c2146 c2179 c2168 c2117 c2160 c2109 c1191 c1186 c1175 c1169 c1259 c2091 c2137 c2126 c2077 c2069 c2066 c2010 c1244 c1234 c1227 c1224 c2084 c2033 c2027 c2023 c1970 c3016 c1292 c1283 c1280 c1274 c2045 c1996 c1985 c1981 c1336 c1322 c1326 c1941 c1931 c1938 c1923 c1394 c1384 c1433 c1368 c1375 c1895 c1884 c1880 c1442 c1428 c1842 c1791 c1833 c1826 c1491 c1486 c1787 c1544 c1745 c1592 c1641
  have c3065 := derive51_3065 z c2557 c2697 c2693 c93 c191 c243 c298 c396 c491 c442 c345 c284 c387 c239 c134 c138 c188 c175 c231 c276 c381 c426 c475
  have c3066 := derive51_3066 z c533 c484 c433 c2697 c191 c535 c3065 c244 c292 c341 c393 c448 c495
  have c3067 := derive51_3067 z c244 c292 c341 c390 c334 c283
  have c3068 := derive51_3068 z c3064 c2557 c45 c2697 c2693 c93 c191 c533 c584 c484 c633 c433 c3066 c3067 c243 c298 c396 c494 c543 c441 c595 c645 c346 c696 c742 c689 c334 c791 c734 c783 c240 c843 c839 c184 c895 c884 c933 c88 c945 c996 c30 c2533 c40 c989 c1042 c2547 c2496 c1034 c1083 c1091 c2490 c2442 c2391 c1143 c1139 c2434 c2383 c1198 c2612 c2343 c2340 c1245 c1233 c2294 c2284 c1296 c1289 c2247 c2233 c2615 c1391 c1334 c2190 c2196 c1383 c2134 c2142 c2091 c1443 c1439 c2083 c1498 c1484 c2040 c2043 c1545 c1533 c1984 c1994 c1596 c1589 c1933 c1944 c1896 c1642 c1634 c1842 c1743 c1683
  have c3069 := derive51_3069 z c2697 c191 c243 c284 c298 c340
  have c3070 := derive51_3070 z c45 c3069 c2557 c2697 c2693 c93 c234 c337 c286 c183 c281 c87 c137 c35 c176 c131 c79 c27 c2698 c2666
  have c3071 := derive51_3071 z c3068 c3064 c2557 c45 c2697 c2693 c93 c191 c434 c383 c3069 c244 c292 c3070 c233 c335 c134 c138 c2667 c187 c275 c181
  have c3072 := derive51_3072 z c2896 c3068 c3071 c487 c482 c431 c583 c45 c276 c180 c2659 c229 c378 c168 c373 c117 c418 c72 c467 c14 c530 c523 c2517 c576 c568 c2474 c2480 c636 c625 c617 c2418 c2367 c2375 c2746 c684 c694 c673 c677 c2327 c2324 c791 c733 c718 c729 c767 c2231 c2268 c2217 c779 c785 c823 c2181 c2188 c2174 c832 c843 c840 c879 c868 c2134 c2145 c2128 c2118 c2067 c898 c890 c932 c917 c2083 c2092 c2078 c2024 c946 c940 c988 c982 c973 c2043 c2031 c2035 c1968 c992 c1041 c1034 c1083 c1029 c1018 c1981 c1989 c1993 c1928 c1917 c1094 c1146 c2982 c1067 c1079 c2897 c1896 c1947 c1874 c1191 c1244 c1135 c1132 c1182 c2607 c1123 c1889 c1881 c1842 c1791 c1828 c1818 c1767 c3016 c1292 c1234 c1217 c1838 c1788 c1730 c1283 c1280 c1733 c1745 c1687 c1336 c1696 c1641 c1634 c1394 c1595 c1442 c1491
  have c3073 := derive51_3073 z c3064 c45 c2697 c191 c244 c292 c341 c3071 c3068 c2557 c2693 c93 c439 c436 c384 c493 c442 c333 c285 c540 c544 c234 c592 c641 c183 c87 c137 c42 c35 c2896 c2542 c2564 c131 c2491 c2392 c2443 c79 c2341 c27 c2531 c2698 c2538 c2433 c2387 c2334 c2283 c2670 c2295 c2235 c2242 c2193 c3072 c275 c179 c2628 c174 c118 c65 c20 c2518 c2735 c2478 c2424 c2376 c2368 c2325 c2317 c2231 c2274 c2181 c2188 c2218 c2134 c2145 c2167 c2083 c2092 c2130 c2043 c2076 c2037 c1995 c1942 c2689 c2588
  have c3074 := derive51_3074 z c338 c286 c2859 c381 c476 c431
  have c3075 := derive51_3075 z c3071 c3068 c3064 c2557 c45 c2697 c2693 c93 c191 c244 c292 c341 c3073 c393 c389 c448 c490 c537 c3074 c233 c336 c134 c2667 c331 c376 c425 c481
  have c3076 := derive51_3076 z c45 c3064 c2697 c191 c3075 c243 c298 c3071 c3068 c396 c493 c540 c490 c441 c346 c389
  have c3077 := derive51_3077 z c45 c3064 c2697 c191 c3068 c3071 c3075 c243 c298 c3076 c439 c384 c395 c345
  have c3078 := derive51_3078 z c45 c3058 c290 c2697 c244 c191
  have c3079 := derive51_3079 z c241 c2744 c195
  have c3080 := derive51_3080 z c384 c333 c3078 c3077 c45 c285 c234 c3079 c292 c341 c442 c543 c488 c590 c598 c646 c432 c2625 c325
  have c3081 := derive51_3081 z c3077 c534 c439 c436 c384 c493 c333 c3078 c3080 c243 c287 c2744 c2890 c2724 c634 c196 c238 c291 c281 c2757 c326 c546 c431 c588 c476 c525
  have c3082 := derive51_3082 z c334 c283 c3077 c534 c45 c341 c243 c2895 c292 c2757 c396 c2558 c2744 c147 c634 c3079 c546 c438 c493 c92 c38 c2541 c189 c237 c592 c641 c588 c382 c87 c693 c638 c690 c625 c2859 c748 c740 c681 c232 c790 c796 c726 c176 c846 c775 c125 c891 c838 c831 c876 c80 c884 c933 c925 c22 c32 c944 c996 c985 c981 c2536 c2525 c2489 c1041 c1026 c1037 c2493 c2482 c2732 c2446 c1087 c1075 c1131 c1093 c2439 c2375 c2392 c1146 c1140 c1176 c2386 c2338 c2332 c2341 c1192 c1187 c1225 c2284 c2295 c2276 c1241 c1237 c1281 c2233 c2242 c2225 c1293 c1290 c1337 c1326 c2193 c2182 c2185 c1348 c1390 c1396 c1375 c2136 c2126 c2143 c1446 c1431 c1438 c2089 c2075 c2097 c1491 c1476 c1484 c2046 c2039 c2032 c1525 c1544 c1533 c1585 c1992 c1941 c1986 c1976 c1592 c1581 c1936 c1637 c1893 c1889 c1693 c1846 c1792
  have c3083 := derive51_3083 z c3081 c45 c389 c386 c3082 c3058 c345 c2697 c298 c191
  have c3084 := derive51_3084 z c3083 c3081 c45 c3058 c346 c2557 c2697 c388 c2693 c191 c93 c298 c244 c396 c339 c438 c239 c2664 c134 c138 c2737 c188 c175
  have c3085 := derive51_3085 z c45 c343 c448 c542 c3077 c2557 c2697 c243 c2719 c2693 c588 c93 c525 c431 c2664 c286 c233 c134 c87 c42 c2565 c2542 c2564 c2443
  have c3086 := derive51_3086 z c2744 c245 c3060 c196
  have c3087 := derive51_3087 z c3083 c3084 c343 c3081 c3077 c534 c45 c292 c393 c496 c448 c538 c2867 c542 c3086 c2719 c3085 c588 c525 c426 c482
  have c3088 := derive51_3088 z c3077 c534 c3081 c3083 c3084 c343 c3087 c241 c291 c3079 c396 c339 c2745 c238 c438 c442 c288 c275 c488 c331 c425
  have c3089 := derive51_3089 z c3077 c534 c3088 c489 c543 c434 c383 c45 c343 c448 c493 c395 c598 c291 c3086 c2557 c2697 c243 c3070 c2693 c233 c335 c93 c134 c138 c2667 c187 c275 c181
  have c3090 := derive51_3090 z c45 c3088 c434 c383 c3089 c3058 c2697 c3069 c191 c244
  have c3091 := derive51_3091 z c3090 c3077 c45 c3058 c346 c2557 c2697 c2693 c191 c93 c298 c244 c2895 c392 c284 c3069 c634 c441 c239 c494 c134 c138 c2867 c542 c188 c87 c125 c696 c643 c175 c231 c42 c35 c80 c742 c690 c276 c325 c2542 c2564 c22 c791 c388 c2491 c2392 c2443 c2536 c2525 c483 c3065 c2341 c2566 c2434 c2482 c2732 c588 c2293 c2383 c2375 c576 c625 c2247 c2289 c2332 c681 c2239 c2276 c737 c726 c2189 c2196 c2225 c775 c787 c2146 c2091 c2182 c831 c876 c843 c840 c2136 c2126 c925 c898 c890 c2958 c2075 c946 c940 c2043 c2039 c2032 c992 c1041 c988 c981 c1989 c1996 c1976 c1034 c1083 c1026 c1942 c1925 c1936 c1094 c1146 c1075 c1131 c1891 c1888 c3035 c1191 c1135 c1176 c1845 c1834 c2762 c1826 c1187 c1225 c1792 c1775 c1243 c1240 c1281 c1735 c1732 c1296 c1290 c1337 c1326 c1686 c1693 c1342 c1391 c1387 c1639 c1443 c1596 c1498
  have c3092 := derive51_3092 z c3067 c393 c440
  have c3093 := derive51_3093 z c433 c384
  have c3094 := derive51_3094 z c3090 c3091 c343 c3093 c390 c437 c440 c393 c292 c339 c241 c3079 c2745 c238 c288 c275 c331 c376
  have c3095 := derive51_3095 z c333 c484 c437 c386 c586 c381 c432 c276 c280 c526 c530 c330 c480 c317 c424 c467
  have c3096 := derive51_3096 z c2890 c634 c2744 c291 c3079 c2757 c344 c392 c494 c542 c2727 c237 c3095 c483 c385 c536 c588 c532 c476 c425
  have c3097 := derive51_3097 z c3094 c3090 c3077 c45 c2558 c2744 c147 c3058 c92 c3059 c3096 c292 c196 c341 c239 c2881 c2886 c333 c440 c495 c483 c539
  have c3098 := derive51_3098 z c3097 c45 c2697 c191 c3094 c3090 c3077 c3078 c298 c333 c345 c396 c389 c442 c491 c483 c539
  have c3099 := derive51_3099 z c2737 c2659 c2658
  have c3102 := derive51_3102 z c45 c3097 c2697 c2693 c2557 c93 c3098 c243 c3094 c283 c234 c183 c87 c42 c2564 c2542 c2491 c2392 c2341 c2443 c137 c285 c2896 c131 c79 c27 c2538 c2433 c35 c2698 c2387 c2334 c2295 c2242 c2191 c2145 c2092 c2041 c191 c292 c341 c1942 c2689 c2588
  have c3103 := derive51_3103 z c3097 c2557 c45 c2697 c2693 c93 c3098 c243 c3094 c283 c234 c183 c87 c35 c137 c285 c2896 c131 c79 c27 c2698 c42 c2538 c3090 c191 c292 c3092 c341 c394 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2480 c2375 c2531 c2473 c2564 c2542 c2491 c2392 c2341 c2443 c2433 c2387 c2334 c2295 c2242 c2191 c2283 c2145 c2674 c2092 c2237 c2041 c2133 c3102 c1995 c2034 c2038 c2087 c2081 c2175 c2126
  have c3104 := derive51_3104 z c45 c3090 c3094 c3097 c2557 c2697 c2693 c191 c93 c3098 c243 c292 c285 c283 c234 c341 c3092 c183 c394 c435 c87 c137 c42 c35 c2896 c2542 c2564 c131 c2491 c2392 c2443 c79 c2341 c27 c2698 c2538 c2433 c2387 c2334 c2283 c2295 c2242 c3099 c275 c179 c2673 c173 c123 c71 c19 c2523 c2480 c2375 c3103 c2184 c2188 c2237 c2231 c2276
  have c3105 := derive51_3105 z c2184 c2188 c2237 c2231 c2325 c2276
  have c3106 := derive51_3106 z c2391 c3104 c46 c2335 c2376 c2387 c2425 c2443 c2437 c2498 c2490 c2481 c2540 c2546 c2526 c42 c2557 c21 c2693 c86 c144
  have c3107 := derive51_3107 z c40 c2693 c90
  have c3108 := derive51_3108 z c2391 c3105 c2283 c2233 c2187 c3106 c2325 c2336 c2796 c2226 c2230 c2384 c2433 c2279 c2444 c2273 c2492 c2541 c2367 c2427 c2485 c2567 c3107
  have c3109 := derive51_3109 z c3107 c2492 c2444 c2546 c2490 c2533
  have c3110 := derive51_3110 z c3104 c46 c3109 c2557 c2561 c2492 c2545 c2444 c2540 c2484
  have c3111 := derive51_3111 z c3110 c2143 c3104 c46 c2557 c2744 c2890 c2561 c95 c144 c2492 c2545 c82 c86 c2444 c34 c3059 c140 c2388 c73 c196 c2283 c131 c242 c291 c2184 c2188 c176 c2896 c2237 c2139 c2176 c237 c281 c288 c2089 c2096 c2125 c334 c2859 c326 c2757 c344 c2042 c2082 c383 c431 c2727 c392 c1991 c2036 c2026 c476 c525 c548 c435 c1986 c1975 c490 c2897 c1943 c1932 c537 c1889 c1897 c1876 c1825 c634 c596 c581 c1846 c1836 c1788 c646 c691 c626 c1792 c1782 c1734 c687 c675 c1741 c1726 c1675 c1683 c1695 c740 c743 c731 c1635 c1646 c1632 c790 c796 c776 c825 c1591 c1576 c1586 c842 c837 c888 c1525 c1536 c1543 c891 c881 c944 c934 c983 c1496 c1482 c1489 c926 c992 c1043 c1442 c1426 c1436 c975 c1391 c1386 c1035 c1343 c1093 c1090 c1297 c1140 c1196
  have c3112 := derive51_3112 z c2693 c90
  have c3113 := derive51_3113 z c3104 c2191 c2241 c2294 c2342 c2391 c3108 c3110 c3111 c2558 c3112 c42 c96 c2542 c145 c2443 c82 c2385 c35 c2284 c2567 c2233 c2187 c2433 c2536 c2336 c2691 c2331 c2382 c2430 c2226 c2230 c2480 c2280 c2417 c2323 c2267
  have c3114 := derive51_3114 z c2497 c2561 c2542 c2557
  have c3115 := derive51_3115 z c2347 c2392 c2441 c3114
  have c3116 := derive51_3116 z c2291 c3115
  have c3117 := derive51_3117 z c3104 c3116 c2294 c2342 c2391 c3110 c2242 c3113 c2498 c2444 c42 c2693 c3112 c2557 c2545 c144 c2539 c82 c86 c2439 c34 c21 c2532 c2476 c2425 c2382 c2388 c2326 c2283 c2275 c2235 c2232 c2186
  have c3118 := derive51_3118 z c3104 c3116 c2294 c2342 c2391 c3117 c2492 c2561 c2541 c3110 c39 c96 c192 c241 c145 c82 c35 c2443 c2567 c2536 c2433 c2691 c2532 c28 c80 c132 c188 c140 c182 c238 c283 c346 c294 c391 c2242 c2191 c3113 c2145 c2092 c2041 c46 c2385 c2426 c2430 c2284 c2336 c2480 c2467 c2233 c2185 c2331 c2417 c2523 c2134 c2374 c14 c2083 c2318 c65 c2278 c2267 c123 c168 c2176 c2224 c217 c229 c273 c2125 c2168 c2117 c280 c318 c2074 c2077 c2859 c336 c326 c367 c2028 c2018 c2035 c384 c3093 c423 c427 c1981 c1967 c1993 c1989 c444 c496 c479 c468 c485 c1931 c1924 c2897 c1946 c541 c538 c532 c517 c573 c1888 c1878 c1868 c1892 c584 c594 c580 c618 c1834 c2762 c1828 c1817 c1841 c633 c642 c691 c626 c667 c1780 c1774 c1718 c1795 c686 c675 c723 c727 c1726 c1675 c1737 c1667 c1742 c734 c783 c744 c779 c768 c1684 c1633 c1627 c1624 c1691 c792 c832 c835 c817 c1581 c1568 c1645 c841 c893 c890 c882 c873 c1528 c1517 c1592 c1585 c946 c940 c932 c918 c2770 c992 c988 c982 c967 c1484 c1433 c1480 c1041 c1034 c1083 c1030 c1426 c1094 c1076 c1387 c1142 c1125 c1136 c1334 c1188 c1233
  have c3119 := derive51_3119 z c3104 c3116 c2294 c2342 c3117 c2443 c2391 c3110 c2492 c2541 c2561 c39 c96 c145 c82 c35 c2567 c2433 c3118 c2387 c2283 c2237 c2242 c3113 c2186 c2181 c2232 c2134 c2083 c192 c241 c2536 c2691 c2532 c28 c80 c132 c188 c140 c182 c238 c283 c346 c294 c391 c2191 c2145 c2092 c2041 c46 c2376 c2674 c2280 c2329 c2478 c2268 c2473 c2217 c2518 c2174 c13 c2128 c2118 c2067 c71 c2078 c2024 c118 c167 c2031 c2035 c1968 c223 c230 c1981 c1993 c1989 c1928 c1917 c268 c317 c2737 c276 c2897 c1946 c1888 c1874 c373 c388 c336 c377 c1881 c1892 c1834 c2762 c1828 c1818 c1767 c429 c418 c433 c444 c1841 c1778 c1724 c485 c482 c467 c496 c541 c1795 c1735 c1731 c1668 c1678 c538 c532 c523 c1742 c1693 c1617 c1628 c584 c594 c579 c568 c1688 c1645 c1574 c633 c642 c691 c629 c617 c673 c1634 c1592 c1541 c1585 c1518 c685 c682 c718 c729 c767 c1580 c1467 c740 c743 c779 c823 c1526 c1537 c790 c796 c838 c832 c879 c868 c1495 c1484 c1433 c842 c884 c929 c917 c1442 c1427 c1393 c891 c944 c933 c985 c982 c973 c1385 c992 c2989 c1032 c1018 c1343 c1339 c1084 c1067 c1289 c1133 c1130 c1186
  have c3120 := derive51_3120 z c3104 c3116 c2294 c2342 c3117 c2443 c2391 c3110 c2492 c2541 c2561 c39 c96 c145 c82 c35 c2567 c2433 c3118 c2387 c2283 c192 c241 c2536 c2691 c2532 c28 c80 c132 c188 c140 c182 c238 c283 c346 c294 c391 c2242 c2191 c3113 c2145 c2092 c2041 c46 c2237 c2134 c2186 c2083 c2232 c2181 c3119 c2375 c2279 c2480 c2428 c2468 c2424 c2368 c2517 c2274 c19 c2218 c66 c2167 c117 c173 c2124 c2130 c218 c229 c267 c2068 c2017 c2076 c279 c323 c2037 c2025 c335 c332 c368 c417 c1984 c1995 c1977 c1974 c388 c382 c429 c473 c1933 c1942 c1928 c1918 c434 c483 c444 c518 c567 c1881 c1891 c1885 c1867 c480 c492 c1831 c1843 c1839 c1824 c536 c526 c2750 c541 c1781 c1789 c1796 c1768 c1717 c584 c594 c635 c623 c1731 c1738 c1742 c1680 c1674 c627 c642 c691 c668 c679 c1684 c1633 c1691 c1626 c1618 c685 c729 c1587 c1645 c1575 c1567 c740 c743 c782 c1534 c1592 c1541 c1524 c1527 c790 c796 c838 c832 c1495 c1483 c1478 c842 c884 c1442 c1431 c891 c944 c933 c1391 c1388 c992 c2989 c1345 c1041 c1094 c1292 c1142 c1241
  have c3121 := derive51_3121 z c726 c730 c678 c674 c618 c567
  have c3122 := derive51_3122 z c2643 c1676 c1725
  have c3124 := derive51_3124 z c1134 c1138 c1086 c1082
  have c3125 := derive51_3125 z c936 c926 c984 c975 c1033 c1044 c1096 c1141 c3124 c1194 c1242 c1291 c1344 c1395 c1390 c2616 c1438 c1487 c1575 c1481
  have c3126 := derive51_3126 z c678 c729 c776 c673 c724 c825 c3125 c878 c818 c822 c772 c759 c716 c660 c620 c609 c518 c566 c419 c510 c459
  have c3127 := derive51_3127 z c876 c880 c828 c824 c717 c768
  have c3128 := derive51_3128 z c1242 c1291 c1395 c1344 c1390 c2616 c1438 c1487 c1575 c1481
  have c3129 := derive51_3129 z c583 c475 c527 c576 c625 c636 c688 c2746 c733 c792 c841 c3121 c786 c834 c883 c894 c946 c991 c3126 c677 c775 c3127 c936 c984 c1033 c1044 c1096 c1141 c3128 c1194 c1134 c3124 c1086 c2947
  have c3130 := derive51_3130 z c2226 c3104 c46 c2269 c2267 c2318 c2218 c2420 c2179 c2167 c3021 c2466 c2126 c2516 c2087 c2075 c2684 c12 c2034 c2029 c64 c1983 c1995 c1976 c116 c1946 c1937 c1925 c166 c216 c1891 c1884 c272 c266 c1845 c1833 c2683 c318 c1792 c1787 c367 c378 c1741 c1734 c430 c1683 c1695 c486 c475 c1646 c534 c583 c1591 c594 c646 c691 c3122 c1637 c1584 c1533 c1545 c1496 c1441 c3129 c528 c468 c472 c420 c360 c416
  have c3131 := derive51_3131 z c468 c472 c420 c360 c416
  have c3132 := derive51_3132 z c1833 c3104 c46 c1926 c2027 c2683 c3122 c1787 c1683 c1637 c1584 c1533 c1545 c1496 c1441 c3129
  have c3133 := derive51_3133 z c3104 c46 c1637 c1584 c1533 c1545 c1496 c1441 c3129
  have c3134 := derive51_3134 z c1833 c2075 c2117 c1695 c1642 c1591 c3132 c1875 c1925 c2029 c1978 c1973 c2071 c2110 c2065 c2015 c1965 c1922 c1915 c1868 c1817 c1829 c1787 c1776 c1683 c1725 c3133 c1679 c1722 c1718 c1771 c1810 c1765
  have c3135 := derive51_3135 z c1891 c1983 c3104 c46 c1935 c1884 c1833 c1845 c1796 c1741 c3134 c1738 c1734 c1787 c1781 c1875 c1826
  have c3136 := derive51_3136 z c2133 c3130 c2226 c3104 c46 c2177 c2126 c2589 c2168 c2117 c2220 c2087 c2075 c2318 c2271 c2215 c2034 c2420 c3021 c1983 c1995 c2466 c1946 c2516 c12 c64 c116 c166 c216 c272 c266 c318 c367 c378 c430 c486 c475 c534 c583 c594 c646 c691 c3131 c528 c3135 c1937 c1980 c1976 c2023 c2029
  have c3137 := derive51_3137 z c2318 c2677 c2420 c2415 c2460 c2676 c2509 c210 c11 c159 c58
  have c3138 := derive51_3138 z c271 c367 c3137 c2317 c2422 c2370 c2410 c2459 c2515 c6 c2791 c57 c115 c160 c265 c359 c415 c419 c471
  have c3139 := derive51_3139 z c476 c377 c3138 c272 c321 c368 c315 c360 c469 c409
  have c3140 := derive51_3140 z c430 c426 c467 c378 c418
  have c3141 := derive51_3141 z c3140 c3139 c475 c378 c429 c318 c322 c424 c272 c309 c471 c365 c410
  have c3142 := derive51_3142 z c318 c322 c272 c259 c216 c160 c109 c64 c6 c2509 c2466 c2410 c2420 c2370
  have c3143 := derive51_3143 z c272 c321 c368 c260 c315 c3000 c360 c417 c470 c209 c524 c465 c166 c580 c574 c510 c110 c57 c626 c636 c559 c12 c675 c2746 c684 c622 c615 c2459 c792 c733 c668 c660 c2422 c2416 c841 c717 c728 c709 c2317 c2629 c786 c776 c765 c769 c2222 c834 c883 c825 c810 c821 c2210 c894 c946 c871 c859 c877 c2159 c924 c915 c935 c932 c2116 c2060 c974 c960 c982 c988 c2070 c2020 c2009 c1030 c1024 c1009 c1034 c1083 c1973 c1977 c1966 c1076 c1065 c1072 c1923 c1935 c1931 c1910 c1125 c1136 c1110 c1118 c1873 c1888 c1881 c1859 c2612 c1159 c1178 c1167 c1830 c1823 c1834 c2762 c1816 c1233 c1215 c1219 c1226 c1776 c1725 c1760 c1770 c1260 c1271 c1286 c1275 c1737 c1720 c1673 c1321 c1327 c1334 c1684 c1677 c1630 c1380 c1576 c1426 c1475
  have c3144 := derive51_3144 z c2478 c2133 c283 c3104 c46 c2474 c2524 c20 c72 c124 c174 c224 c230 c280 c2737 c336 c388 c3093 c444 c496 c541 c3130 c3136 c2179 c2173 c2123 c2130 c2087 c2076 c2034 c2025 c1983 c1995 c1946 c1891 c3141 c3142 c378 c426 c475 c486 c527 c538 c583 c594 c646 c691 c3143 c271 c367 c3137 c468 c472 c2317 c2221 c420 c524 c2422 c2370 c460 c580 c574 c2366 c509 c626 c636 c2310 c565 c610 c675 c2746 c684 c2216 c621 c671 c659 c792 c733 c2160 c724 c727 c715 c760 c841 c2109 c2066 c774 c782 c785 c809 c2072 c2010 c824 c838 c832 c865 c2018 c1967 c1959 c874 c880 c884 c894 c933 c921 c910 c1979 c1919 c1916 c930 c942 c991 c959 c971 c1937 c1926 c1877 c1860 c1809 c1870 c986 c975 c1027 c1024 c1015 c1884 c1823 c1827 c1034 c1083 c1044 c1074 c1080 c1060 c1833 c1845 c1773 c1766 c1781 c1785 c1092 c1126 c1136 c1121 c1109 c1796 c1723 c1710 c1731 c1738 c1141 c1175 c2612 c1194 c1172 c1165 c1210 c1680 c1659 c1670 c1235 c1242 c1291 c1228 c1218 c1259 c1626 c1622 c1276 c1286 c1319 c1575 c1568 c1325 c1344 c1334 c1377 c1529 c1385 c1432
  have c3145 := derive51_3145 z c2226 c2325 c2327 c2376 c2478 c3144 c2418 c2367
  have c3146 := derive51_3146 z c2175 c2225 c283 c3104 c46 c2478 c2375 c2329 c2278 c2273 c2324 c2418 c2422 c2474 c2372 c2524 c2359 c2409 c20 c2316 c2465 c72 c2260 c2510 c124 c174 c2220 c2209 c5 c224 c230 c2172 c2166 c63 c280 c2737 c2129 c2118 c2067 c2110 c2059 c110 c336 c388 c2087 c2076 c2027 c2019 c2016 c159 c3093 c444 c2034 c1977 c1973 c1960 c215 c260 c496 c1983 c1995 c1935 c1931 c1923 c1909 c271 c309 c541 c1946 c1888 c1881 c1873 c1866 c321 c365 c410 c1891 c1834 c2762 c1845 c1830 c1823 c1810 c374 c377 c421 c459 c1792 c1776 c1725 c1759 c1770 c430 c476 c471 c522 c515 c1741 c1737 c1716 c1660 c1722 c486 c527 c568 c578 c560 c1695 c1684 c1609 c1679 c1668 c534 c583 c617 c626 c636 c609 c1642 c1633 c1626 c1617 c594 c646 c677 c2746 c684 c669 c665 c1591 c1575 c1587 c1569 c1566 c691 c792 c733 c724 c727 c710 c759 c1534 c1545 c1527 c1523 c1510 c841 c774 c782 c785 c815 c1483 c1480 c1492 c1473 c1459 c824 c838 c832 c871 c1426 c1437 c1441 c1422 c884 c894 c933 c930 c1375 c1384 c1395 c1333 c1368 c942 c991 c986 c1329 c1044 c1287 c2615
  have c3147 := derive51_3147 z c3104 c3116 c2294 c2242 c2342 c2391 c2191 c3113 c3110 c2145 c2092 c2041 c3117 c2492 c2443 c2561 c2541 c39 c96 c145 c192 c82 c241 c140 c35 c2567 c2433 c2536 c2691 c2532 c28 c80 c132 c182 c188 c238 c283 c294 c346 c391 c3118 c2387 c3120 c2235 c2133 c3145 c3146 c2376 c2480 c2428 c2277 c2424 c2317 c2368
  have c3148 := derive51_3148 z c2091 c2192 c2144
  have c3149 := derive51_3149 z c2434 c3104 c46 c2292 c2341 c2394 c2442 c2491 c2485 c2543 c2540 c3112 c42
  have c3151 := derive51_3151 z c3147 c3104 c2434 c3149 c2295 c2348 c2395 c2445 c2498 c2489 c2534 c29 c2545 c41 c87 c96 c2558 c145
  have c3152 := derive51_3152 z c3104 c46 c146 c2557 c96 c192 c139 c241 c184 c233 c289 c293 c334 c2895 c345 c395 c383 c439 c446 c484 c492 c533 c541 c634 c589
  have c3153 := derive51_3153 z c3104 c46 c2431 c3151 c2483 c2480 c2536 c30 c81 c3152 c2693 c143 c139 c2890 c184 c233 c2886 c195 c296 c2723 c245 c342 c548 c391 c444 c496 c484 c533 c589 c634
  have c3154 := derive51_3154 z c2484 c2537
  have c3155 := derive51_3155 z c3154 c2533 c2487
  have c3156 := derive51_3156 z c2693 c3112 c2557 c31 c144 c140
  have c3157 := derive51_3157 z c3104 c3156 c42 c2561 c2557 c96 c35 c145 c82
  have c3158 := derive51_3158 z c3104 c42 c2561 c2557 c36 c96 c88 c140
  have c3159 := derive51_3159 z c3157 c3158 c2693 c3112 c2557 c34 c144 c82
  have c3160 := derive51_3160 z c3153 c2476 c2427 c2525 c3155 c27 c74 c125 c181 c3159
  have c3161 := derive51_3161 z c3104 c46 c81 c3152 c184 c143 c2693 c233 c2890 c2886 c195 c296 c2723 c245 c342 c548 c391 c444 c496 c484 c533 c589 c634
  have c3162 := derive51_3162 z c2558 c2561 c38
  have c3164 := derive51_3164 z c3104 c3162 c2557 c96 c145 c3152 c140
  have c3165 := derive51_3165 z c3164 c2693 c3112 c2557 c144 c140 c82 c3161
  have c3166 := derive51_3166 z c3112 c2557 c3165 c2693 c196 c242 c291 c2745 c238 c284 c344 c392 c2757 c144 c139 c333 c2890 c37 c2368 c2424 c3160 c3147 c84 c30 c2545 c2533 c2492 c2441 c2438 c2395 c2333 c2380 c2295 c2284 c2384 c2326 c3149 c2245 c2233 c2275 c2476 c2192 c2525 c2141 c80 c24 c132 c2518 c2522 c20 c2852 c232 c2472 c2509 c72 c2187 c2227 c2176 c2459 c11 c124 c174 c2134 c2843 c2125 c2416 c2676 c2629 c2360 c58 c224 c2083 c2095 c2077 c159 c2320 c2266 c280 c274 c2042 c2031 c2035 c2842 c210 c2218 c2210 c2859 c326 c2759 c1991 c1988 c1981 c259 c2167 c2121 c438 c386 c2733 c1945 c1883 c2927 c322 c360 c2073 c2116 c2060 c3096 c494 c483 c427 c476 c1892 c1843 c1837 c409 c2023 c2009 c2867 c542 c584 c417 c525 c1795 c1784 c469 c465 c1973 c1966 c644 c1742 c1733 c521 c510 c1930 c1923 c1910 c692 c1691 c577 c574 c559 c1825 c1859 c1870 c741 c624 c630 c615 c1822 c1816 c686 c676 c671 c660 c1779 c1768 c1717 c1760 c1709 c734 c783 c725 c721 c709 c3028 c1669 c1666 c794 c777 c774 c765 c1675 c1687 c1627 c1620 c1610 c842 c832 c835 c824 c810 c1634 c1645 c1585 c1573 c1559 c888 c882 c934 c874 c859 c1580 c1592 c1541 c1516 c1522 c983 c930 c924 c915 c1526 c1475 c1537 c1460 c1468 c976 c960 c971 c1495 c1484 c1433 c1409 c1417 c1429 c1036 c1025 c1021 c1442 c1393 c1366 c1369 c1387 c1376 c1084 c1074 c1345 c1320 c1327 c1334 c1130 c1277 c1285 c1231
  have c3167 := derive51_3167 z c125 c181
  have c3168 := derive51_3168 z c3165 c2693 c3112 c2557 c144 c3166 c86 c3167 c176 c131
  have c3169 := derive51_3169 z c2480 c2538
  have c3170 := derive51_3170 z c2368 c2424 c3104 c3160 c3168 c3162 c2557 c96 c145 c3152 c87 c42 c35 c3169 c2536 c2482 c2432 c2486
  have c3171 := derive51_3171 z c3104 c3162 c2557 c96 c145 c3152 c87 c42 c35 c2542 c3169 c2491 c2536 c2482 c2486 c2432 c2443 c2439 c2376 c2389 c2336
  have c3172 := derive51_3172 z c3112 c37 c2545 c2534 c2492 c2483 c2441 c2435 c2389 c2393 c2339
  have c3173 := derive51_3173 z c2693 c3112 c2557 c144 c86 c3172 c34 c21 c2476 c2532
  have c3174 := derive51_3174 z c3147 c3165 c3104 c46 c2368 c2424 c3170 c3171 c2693 c3112 c2557 c37 c144 c139 c3173 c84 c30 c2545 c2533 c2492 c2441 c2438 c2395 c2333 c2295 c2384 c3149 c2476 c2525 c80 c132 c182
  have c3175 := derive51_3175 z c3174 c3147 c3165 c3104 c46 c2693 c3112 c2557 c37 c144 c139 c3173 c30 c2545 c2533 c2492 c2441 c2438 c2395 c2333 c2295 c2335 c2384 c3149 c2427 c2378 c2373
  have c3176 := derive51_3176 z c3104 c3162 c2557 c96 c145 c3152 c87 c42 c2542 c2491 c35 c2476 c2536 c2486 c2443 c2439 c2432 c2389 c2376 c2336
  have c3177 := derive51_3177 z c3147 c3104 c3162 c2557 c96 c145 c3152 c87 c42 c35 c2542 c2491 c3176 c2488 c2445 c2392 c2341 c2295
  have c3178 := derive51_3178 z c3177 c3112 c2557 c3165 c2693 c196 c242 c291 c2745 c144 c139 c3104 c46 c3173 c84 c3147 c30 c2533 c37 c2545 c2492 c2438 c2333 c2384 c2441 c2395 c2295 c3149 c2476 c2525 c80 c132 c182 c232 c288 c2757 c344 c392 c238 c333 c24 c3175 c2735 c20 c72 c124 c174 c224 c280 c2859 c438 c494 c542 c2867 c3096 c326 c386 c483 c584 c644 c692 c741 c535 c274 c2284 c2245 c2192 c2141 c2335 c2429 c2325 c2233 c2890 c2367 c2417 c2846 c2273 c2522 c2470 c2277 c2321 c2230 c2223 c2510 c2466 c2410 c2316 c2187 c2176 c5 c2260 c2134 c2125 c63 c2209 c2083 c2095 c110 c2172 c2166 c2042 c159 c2118 c2067 c2110 c2059 c1991 c215 c2079 c2019 c2016 c3000 c2037 c2026 c1977 c1970 c1960 c309 c321 c1984 c1927 c1923 c1909 c372 c365 c410 c418 c1933 c1945 c1885 c1881 c1873 c1866 c428 c459 c467 c1892 c1843 c1831 c1838 c1823 c1810 c525 c519 c515 c1795 c1784 c1780 c1773 c1759 c577 c574 c560 c1742 c1733 c1726 c1716 c1660 c1722 c624 c630 c609 c1691 c1675 c1687 c1609 c1668 c686 c676 c672 c665 c1634 c1645 c1617 c1629 c734 c783 c725 c718 c710 c759 c1583 c1580 c1592 c1541 c1566 c1569 c794 c778 c767 c819 c815 c1525 c1537 c1520 c842 c836 c826 c877 c871 c1495 c1484 c1433 c1473 c891 c884 c933 c927 c1442 c1393 c1430 c944 c985 c982 c1387 c992 c1043 c1038 c1334 c1345 c1094 c1283 c1142 c1243
  have c3179 := derive51_3179 z c3178 c3177 c3175 c2371 c3147 c3104 c46 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c2384 c3149 c2429 c2325 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c2476 c84 c2525 c24 c2735 c2418 c2520 c196 c242 c291 c2745 c80 c132 c182 c232 c288 c2757 c344 c392 c238 c333 c20 c72 c124 c174 c224 c280 c2859 c438 c494 c542 c2867 c3096 c326 c386 c483 c584 c644 c692 c741 c535 c274 c2890 c2279 c2176 c2228 c2797 c2322 c2125 c2223 c2410 c2310 c2844 c2515 c2259 c2077 c2118 c2122 c6 c2791 c57 c2216 c2031 c2035 c2842 c2073 c2109 c2066 c115 c1988 c1981 c2023 c2010 c160 c209 c1883 c2927 c1945 c1973 c1959 c316 c1843 c1837 c1892 c1930 c1923 c1916 c359 c321 c1795 c1784 c1825 c1860 c1809 c1870 c371 c1742 c1733 c1820 c424 c427 c415 c1691 c1777 c1773 c1766 c471 c526 c2750 c460 c1730 c1723 c1710 c509 c521 c1676 c1687 c1659 c1670 c572 c565 c610 c1625 c1634 c1645 c1622 c1616 c628 c618 c667 c659 c1585 c1592 c1541 c1579 c1568 c1560 c686 c676 c727 c715 c719 c760 c1526 c1475 c1537 c1509 c734 c783 c771 c777 c809 c1495 c1484 c1433 c1469 c794 c824 c832 c835 c865 c1442 c1427 c1393 c842 c874 c888 c882 c934 c921 c910 c1385 c1381 c930 c980 c959 c1343 c1339 c1331 c1281 c1025 c1022 c1289 c1231 c1078 c1126
  have c3180 := derive51_3180 z c2793 c2897 c2129 c1933 c2123 c2037 c2080
  have c3181 := derive51_3181 z c1818 c1822 c1871 c1910 c1865
  have c3192 := derive51_3192 z c1775 c1826 c3104 c46 c1737 c1834 c1887 c1788 c1943 c1846
  have c3193 := derive51_3193 z c3192 c1734 c2762 c1836
  have c3194 := derive51_3194 z c1984 c1988 c2037 c1976
  have c3195 := derive51_3195 z c1775 c1826 c1875 c3193 c3194 c1945 c1887 c1892 c1834 c2762 c1841 c1795 c1684 c1742 c1691 c1592 c1645
  have c3196 := derive51_3196 z c1892 c1841 c1795 c1742 c1691 c1592 c1645
  have c3197 := derive51_3197 z c1834 c2762 c1737 c1684 c3196 c1945 c1889
  have c3198 := derive51_3198 z c1984 c2838
  have c3199 := derive51_3199 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3195 c3197 c3198 c1945 c1887 c1892 c1831 c1838 c1726 c1784 c3196 c1733 c1687
  have c3202 := derive51_3202 z c1984 c1988 c2037 c2031 c2076
  have c3203 := derive51_3203 z c2025 c1975 c2129 c2078 c2171 c2073 c2165 c2115 c2065 c2022 c2015 c1968 c1917 c1929 c1876 c1825 c3181 c1779
  have c3204 := derive51_3204 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3179 c2175 c3202 c1945 c1892 c1841 c2277 c2268 c2217 c3180 c1934 c2035 c3199 c3203 c2026 c2127 c2763 c1887 c1834 c2762 c3196 c1795 c1742 c1688 c1731 c1825 c1776
  have c3205 := derive51_3205 z c1934 c3104 c46 c3203 c2026 c2127 c2763 c1887 c1834 c2762 c1795 c1742 c1735 c1691 c1597 c1541 c1643 c1442 c1495 c1634 c1686 c1583 c1537 c1732 c1681 c1576 c1580 c1630 c1617 c1673 c1718 c1767 c1779 c1823 c1876 c1868 c1977 c1917
  have c3206 := derive51_3206 z c1834 c2762 c1795 c1737 c1742 c1684 c1691 c1633 c1597 c1541 c1442 c1495 c1538 c2770 c1575 c1626 c1675
  have c3207 := derive51_3207 z c3206 c1887 c1836 c1795 c1784 c1882 c1831 c1742 c1733 c1726 c1691 c1687 c1597 c1634 c1541 c1583 c2830 c1442 c1495 c1537
  have c3208 := derive51_3208 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3179 c2175 c3202 c1945 c1892 c1841 c2277 c2268 c2217 c3180 c1934 c2035 c3204 c3205 c3206 c1887 c3207 c1838 c1775 c1826
  have c3209 := derive51_3209 z c1834 c1795 c1742 c1691 c2762 c3104 c46 c3206 c1597 c1735 c1541 c1643 c1442 c1495 c1634 c1686 c1583 c1732 c1681 c1537 c1576 c1580 c1630 c1617 c1673 c1718 c1767 c1779 c1823 c1876 c1868 c1977 c1917
  have c3210 := derive51_3210 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3179 c2175 c3202 c1945 c1892 c1841 c2277 c2268 c2217 c3180 c1934 c2035 c2371 c2320 c2315 c3208 c2210 c2171 c2129 c2025 c2763 c1887 c1834 c2762 c1795 c1742 c3209 c3199 c3196 c1688 c1731 c1825 c1776
  have c3211 := derive51_3211 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3179 c2175 c3202 c1945 c1892 c1841 c2277 c2268 c2217 c3180 c1934 c2035 c2371 c2320 c2315 c3199 c3204 c2210 c2171 c2129 c2025 c2763 c1887 c1834 c2762 c1795 c3196 c1742 c1688 c1731 c1825 c1776
  have c3212 := derive51_3212 z c1876 c1829 c1780 c1977 c1823 c1917 c1868
  have c3213 := derive51_3213 z c2025 c3203 c2129 c2210 c2171
  have c3214 := derive51_3214 z c1934 c3104 c46 c1887 c1834 c2762 c1795 c1742 c1735 c1691 c1597 c1643 c1686 c1732 c3212 c1875 c1779 c1928 c1979 c1974 c1923 c2929 c2021
  have c3215 := derive51_3215 z c3213 c2026 c2127 c2118 c3214 c2763
  have c3216 := derive51_3216 z c1437 c1334 c1386 c1479 c1237 c1381 c1473 c1276 c1423 c1330 c1373
  have c3217 := derive51_3217 z c1435 c1333 c1426 c1238 c1287 c1375 c1281
  have c3218 := derive51_3218 z c1536 c1581 c1483 c1627 c1525 c3217 c1437 c3216 c1479 c1518 c1567
  have c3219 := derive51_3219 z c3013 c1672 c1721 c1715 c1760
  have c3220 := derive51_3220 z c1391 c1345 c1292 c1241 c1142 c1094 c1195 c1134 c1190 c3218
  have c3221 := derive51_3221 z c2118 c2067 c1876 c1928 c1979 c3028 c1777 c1923 c2021 c1675 c2931 c2015 c2930 c1965 c1870 c1767 c1865 c3219 c1629 c1576 c1587 c1525 c1483 c3220 c1384 c1388 c1437 c1431
  have c3222 := derive51_3222 z c1587 c1483 c1675 c1576 c3220 c1525 c1384 c1388 c1437 c1431
  have c3223 := derive51_3223 z c1384 c1388 c1437 c1476 c1431
  have c3224 := derive51_3224 z c1476 c1480 c1529 c1523
  have c3225 := derive51_3225 z c1391 c1628 c1677 c1575 c1617 c3223 c1345 c1292 c1241 c1142 c1094 c1195 c1134 c1190 c3224 c1437 c1333 c3217 c1238 c1287 c1425 c1326 c1281
  have c3226 := derive51_3226 z c1391 c1384 c1345 c1292 c1241 c1142 c1094 c1195 c1134 c1190 c3217
  have c3227 := derive51_3227 z c1633 c1587 c1483 c3222 c1726 c1827 c1818 c1767 c3225 c3013 c1677 c1623 c1721 c1576 c1525 c3226 c1437 c1479 c1522 c1518 c1572 c1559 c1615 c1660
  have c3229 := derive51_3229 z c1629 c1726 c1679 c1827 c1673 c1818 c1767
  have c3230 := derive51_3230 z c1934 c3104 c46 c2026 c2127 c2118 c2067 c2763 c1887 c1834 c2762 c1795 c1737 c1742 c1684 c1691 c1633 c1645 c1541 c1447 c1493 c3221 c1875 c1977 c1968 c1917 c3227 c1585 c1536 c1582 c3229 c1630 c1725 c1778 c1829 c2978 c1871 c1668 c1672 c1722 c1709 c1810 c1765
  have c3231 := derive51_3231 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c2476 c84 c2525 c24 c2735 c2418 c2520 c196 c242 c291 c2745 c80 c132 c182 c232 c288 c2757 c344 c392 c238 c333 c20 c72 c124 c174 c224 c280 c2859 c438 c494 c542 c2867 c3096 c326 c386 c483 c584 c644 c692 c741 c535 c274 c2890 c2371 c3179 c2277 c2175 c2268 c2320 c2217 c2315 c2366 c2460 c2516 c12 c2847 c64 c372 c116 c428 c166 c525 c216 c266 c322 c417 c3001 c578 c626 c686 c675 c734 c783 c794 c842 c891 c2976 c944 c992 c1041 c3180 c3202 c1934 c1945 c2035 c1892 c1841 c3210 c3211 c3215 c3230 c2025 c1975 c2129 c2078 c2171 c2073 c2210 c2165 c2115 c2065 c2022 c1968 c1917 c1929 c1887 c1876 c1834 c2762 c3028 c3193 c1777 c1795 c1675 c1684 c1742 c1633 c1691 c2770 c1597 c1541 c1447 c1391 c3227 c1585 c1629 c1581 c1484 c3013 c1531 c1433 c1623 c1573 c1523 c1473 c1480 c1430 c1387 c1375 c1345 c1334 c1292 c1283 c1241 c1142 c1195 c1237 c1276 c1280 c1329 c1323 c1368
  have c3232 := derive51_3232 z c1480 c1484 c1531 c1433 c1473 c1426 c1387 c1375 c1345 c1334 c1292 c1283 c1241 c1142 c1195 c1237 c1276 c1280 c1329 c1323 c1368
  have c3233 := derive51_3233 z c3104 c46 c1643 c1640 c1742 c1696
  have c3234 := derive51_3234 z c3013 c1668 c1777 c1773 c1829
  have c3235 := derive51_3235 z c1630 c1676 c1725 c3234 c1623 c1573 c1523 c3232
  have c3236 := derive51_3236 z c1629 c3229 c1726 c1679 c1827 c1673 c1817 c1718
  have c3237 := derive51_3237 z c1491 c1542 c1591 c1442 c1391 c3104 c46 c1493 c3147 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3231 c2318 c2279 c2175 c3202 c1945 c1892 c1841 c2476 c84 c2525 c24 c2735 c2418 c2520 c196 c242 c291 c2745 c80 c132 c182 c232 c288 c2757 c344 c392 c238 c333 c20 c72 c124 c174 c224 c280 c2859 c438 c494 c542 c2867 c3096 c326 c386 c483 c584 c644 c692 c741 c535 c274 c2890 c1535 c1582 c3233 c1634 c1683 c1585 c1644 c1747 c1793 c1784 c1833 c1885 c2848 c372 c2791 c428 c12 c525 c64 c116 c166 c216 c266 c322 c417 c3001 c578 c626 c686 c675 c734 c783 c794 c842 c2976 c1735 c3236 c891 c944 c3235 c1041 c992
  have c3238 := derive51_3238 z c2793 c3180 c2129 c2168
  have c3239 := derive51_3239 z c2761 c2798 c2309
  have c3240 := derive51_3240 z c1742 c1793 c1643 c1585 c1536 c1633 c1737 c1686 c1732 c1681 c1630 c3212 c1578 c1779 c1618 c1723 c1667
  have c3241 := derive51_3241 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3231 c2318 c2279 c2175 c3202 c1945 c1892 c1841 c2267 c3238 c1934 c2035 c2369 c3239 c2129 c2025 c2763 c1887 c1834 c1795 c1742 c1691 c2762 c3209 c1597 c1541 c1447 c1493 c3237 c3240
  have c3242 := derive51_3242 z c3147 c3104 c46 c3177 c3165 c2693 c3112 c2557 c144 c139 c3173 c30 c2533 c37 c2545 c2492 c2438 c2333 c2284 c2441 c2395 c2295 c2245 c2192 c2141 c2233 c2335 c3175 c2384 c3149 c2429 c2325 c3178 c2796 c2187 c2134 c2095 c2042 c1991 c2083 c3231 c2318 c2279 c2175 c3202 c1945 c1892 c1841 c2267 c3238 c1934 c2035 c2369 c3239 c2129 c2025 c2763 c1887 c1834 c1795 c1742 c2762 c3196 c3199 c1688 c1731 c1825 c1776
  have c3243 := derive51_3243 z c2763 c1887 c1834 c1795 c1742 c3104 c46 c1691 c1597 c1643 c2762 c1934 c1735 c3214 c1686 c1732 c3212 c1875 c1928 c1979 c1974 c2764
  have c3244 := derive51_3244 z c1674 c1722 c1771 c1765 c1810 c1859
  have c3245 := derive51_3245 z c1391 c1345 c1292 c1241 c1142 c1195 c1094 c1134 c1190 c1437 c3226 c1333 c1425 c1238 c1287 c1326 c1281
  have c3246 := derive51_3246 z c3147 c3165 c3104 c46 c3177 c2693 c3112 c3175 c196 c2557 c37 c242 c291 c2890 c144 c2745 c139 c3173 c84 c30 c2545 c2533 c2492 c2441 c2438 c2395 c2333 c2295 c2335 c2284 c2384 c3149 c2245 c2233 c2476 c2429 c2192 c2525 c2325 c2141 c24 c80 c2735 c132 c20 c182 c232 c72 c238 c288 c124 c174 c2757 c344 c333 c224 c392 c280 c274 c2859 c326 c438 c386 c3096 c494 c483 c535 c2867 c542 c584 c644 c692 c741 c3178 c2418 c2796 c2520 c2187 c2134 c2083 c2095 c2042 c1991 c3231 c2369 c2318 c2279 c2267 c2175 c3202 c1945 c1892 c1841 c3238 c2848 c1934 c372 c2791 c2035 c428 c12 c525 c64 c116 c166 c216 c266 c322 c417 c3001 c3239 c578 c2129 c626 c2025 c686 c675 c2763 c734 c783 c1887 c794 c2762 c842 c891 c2976 c944 c992 c1041 c1834 c1795 c1742 c1691 c3242 c3209 c1597 c3241 c1541 c1643 c1447 c1493 c3243 c1737 c1633 c3227 c1587 c3222 c1483 c1726 c3028 c3225 c1827 c1876 c1817 c1977 c1919 c3244 c1679 c1575 c3223 c3245 c1476 c3224 c1529 c1568
  have c3248 := derive51_3248 z c1773 c2978 c1818 c1927 c1923 c1979
  have c3257 := derive51_3257 z c1345 c1334 c1292 c1283 c1241 c1142 c1096 c1195 c1139 c1189
  have c3264 := derive51_3264 z c2335 c2382 c2332
  have c3265 := derive51_3265 z c3264 c2375 c2326
  have c3266 := derive51_3266 z c2955 c1934 c1944 c2036 c1992 c2041 c2084 c2094 c2133 c2142 c2240 c2244 c2283 c2185 c2292 c2341 c3265 c2225 c2276 c2375 c2336 c2426 c2377 c2394 c2384 c2475 c2442 c2433 c2491 c2486 c2544 c2534 c2557 c38 c29 c2744 c144 c84 c22 c26 c2528 c2524 c2468 c2417
  have c3267 := derive51_3267 z c3246 c3147 c3104 c46 c3266 c1943 c1940 c1996 c1990 c2042 c2037 c2091 c3148 c2140 c2192 c2240 c2190
  have c3268 := derive51_3268 z c3104 c46 c1996 c2038 c1934 c1943 c1990 c2042 c2084 c3148
  have c3269 := derive51_3269 z c3147 c3104 c46 c1891 c3267 c3268 c1940 c2955 c1944 c1992 c2041 c2035 c2093 c2192 c2090 c2146
  have c3270 := derive51_3270 z c3147 c3104 c3269 c1897 c1942 c1991 c2047 c2092 c2141 c2197
  have c3272 := derive51_3272 z c2240 c2190
  have c3273 := derive51_3273 z c3272 c2233 c2184
  have c3277 := derive51_3277 z c3104 c46 c2047 c2095 c1946 c2090 c2955
  have c3281 := derive51_3281 z c2096 c2083 c2040 c1933 c1984
  have c3282 := derive51_3282 z c3147 c3165 c3104 c46 c2197 c2144 c3281 c2094 c2134 c2233 c2284 c2246 c2333 c2292 c2393 c2341 c2389 c2434 c2445 c2483 c2498 c2546 c2539 c2557 c38 c30 c2744 c144 c139
  have c3283 := derive51_3283 z c2283 c2244 c2185 c2292 c2341 c3265 c2225 c2276 c2375 c2336 c2377 c2426 c2394 c2384 c2475 c2442 c2433 c2491 c2486 c2544 c2534 c2557 c38 c29 c2744 c144 c84 c22 c26 c2528 c2524 c2468 c2417
  have c3284 := derive51_3284 z c3246 c3147 c3104 c46 c3282 c3283 c2284 c2243 c2333 c2295 c2396 c2348 c2442 c2389 c2491 c2434 c2483 c2543 c2539 c2558 c3112 c96 c30 c145 c3152
  have c3285 := derive51_3285 z c2240 c2184
  have c3286 := derive51_3286 z c3147 c3273 c3285 c2244 c2292 c2341 c2283 c3246 c3104 c46 c2393 c2390 c2336 c2440 c2446 c2382 c2492 c2541 c2425 c3107 c2488 c2534
  have c3287 := derive51_3287 z c3246 c3147 c3165 c3273 c3285 c2283 c2244 c2292 c3286 c2384 c2335 c2433 c2377 c3149 c2475 c2486 c2534 c29 c134 c84 c22 c26 c2528 c2524 c2468 c2417
  have c3288 := derive51_3288 z c2284 c3283 c2245 c2295 c2348 c2339 c2384 c2395 c2445 c2433 c2498 c2489 c2545 c2534 c2558 c3112 c96 c29 c145 c87
  have c3289 := derive51_3289 z c3287 c3147 c3104 c3246 c3288 c2283 c2240 c2133 c3284 c3270 c46 c2192 c2141 c2093 c2090 c2047 c3277 c2034 c1892 c1994
  have c3290 := derive51_3290 z c3104 c46 c3147 c3246 c3287 c3284 c3288 c2283 c2240 c2133 c3289 c2197 c2144 c2096 c2090 c2042 c2034 c2955 c1991 c1940
  have c3291 := derive51_3291 z c2375 c2326 c2232 c2275
  have c3292 := derive51_3292 z c2126 c2075
  have c3293 := derive51_3293 z c2391 c2232 c2282 c2332 c2338 c2388 c2444 c2433 c2492 c2534 c2538 c2486 c2732
  have c3294 := derive51_3294 z c3290 c2296 c3165 c3104 c46 c2239 c2186 c2134 c2189 c2083 c2192 c2243 c2141 c2095 c2342 c2290 c2042 c2391 c1991 c3110 c3293 c2226 c2182 c2275 c2126 c3292 c2338 c2331 c2032 c2035 c2384 c2376 c1976 c2444 c2433 c2425 c1925 c2492 c2541 c2534 c2481 c2561 c39 c96 c36 c2526 c145 c196 c21 c241 c79 c126 c187 c175 c231 c238 c2737 c276 c294 c284 c342 c333 c391 c385 c381 c440 c443 c426 c490 c496 c475 c531 c2867 c542 c538 c576 c584 c625 c633 c644 c685 c681 c692 c743 c737 c726 c793 c1986 c775 c790 c848 c840 c2897 c1943 c1889 c831 c890 c896 c1882 c1897 c1846 c1839 c876 c946 c1826 c1792 c937 c925 c991 c1786 c1775 c1732 c1741 c988 c981 c1738 c1676 c1034 c1083 c1044 c1026 c1684 c1695 c2819 c1625 c1092 c1075 c1642 c1585 c1141 c1135 c1591 c1543 c1539 c1193 c1190 c1496 c1246 c1442 c1292 c1341
  have c3295 := derive51_3295 z c2234 c2183
  have c3296 := derive51_3296 z c3104 c46 c3290 c3295 c3294 c2293 c3116 c2290 c2340 c2396 c2348 c2390 c2446 c2491 c3165 c2282 c2332 c2382 c2432 c2438 c2488 c2533 c2544 c42 c2557 c2693 c144 c139 c86 c32 c28 c2526
  have c3297 := derive51_3297 z c3104 c46 c3290 c3295 c3294 c2293 c3116 c2290 c2340 c2396 c2348 c2390 c2446 c2491 c3296 c2276 c2325 c2381 c2426 c2437 c2487 c2543 c2540 c3112 c42
  have c3298 := derive51_3298 z c3290 c3165 c3104 c46 c3295 c3294 c2293 c3116 c2242 c2348 c2290 c2191 c2340 c2145 c2390 c2396 c2092 c2041 c2446 c2491 c3297 c2236 c2186 c2134 c2226 c2182 c2083 c2275 c2126 c3292 c2331 c2032 c2035 c2376 c1976 c1993 c1986 c2425 c2437 c1925 c2897 c1946 c2488 c2481 c1888 c1882 c1892 c1841 c2534 c2544 c2526 c1834 c2762 c1826 c29 c2557 c21 c1795 c1775 c1732 c3059 c2744 c2890 c79 c1742 c1735 c1676 c1686 c196 c126 c1691 c2819 c1625 c1582 c1643 c242 c291 c175 c231 c1589 c1526 c1597 c238 c2737 c276 c1546 c1539 c1486 c1475 c1432 c284 c1492 c1438 c1376 c2757 c344 c333 c1441 c1395 c1384 c1333 c1325 c392 c385 c381 c1342 c1285 c1282 c1226 c437 c426 c1291 c1243 c1239 c1186 c1175 c2747 c493 c475 c1196 c1138 c1132 c531 c540 c548 c1142 c1091 c1084 c1076 c587 c576 c1033 c1045 c1025 c646 c625 c992 c985 c982 c688 c936 c734 c783 c839 c893
  have c3299 := derive51_3299 z c3298 c3290 c3104 c2338 c2281 c3115 c2296 c2225 c2242 c2188
  have c3300 := derive51_3300 z c275 c2025 c3298 c2143 c3290 c3165 c3104 c46 c2293 c2191 c2396 c2348 c2139 c2442 c2438 c2086 c2096 c2491 c2484 c2036 c2042 c42 c2544 c31 c1993 c1982 c1988 c2693 c2557 c3059 c1926 c1945 c1934 c1883 c196 c2890 c237 c1875 c1892 c1841 c242 c291 c287 c1835 c1832 c343 c340 c331 c1789 c1793 c1776 c2863 c390 c376 c1747 c1739 c1725 c440 c446 c425 c1696 c1689 c1682 c496 c488 c481 c526 c2750 c1642 c1626 c1575 c1636 c541 c534 c583 c631 c1591 c1586 c1532 c594 c646 c687 c676 c1543 c1539 c1489 c1476 c1425 c691 c740 c743 c725 c1496 c1436 c1382 c790 c796 c781 c826 c1442 c1393 c1326 c842 c837 c1388 c1275 c891 c887 c1345 c1334 c943 c1292 c998 c1235 c3257 c1193 c1092
  have c3301 := derive51_3301 z c3298 c2184 c3290 c3165 c3104 c46 c2334 c3299 c2275 c2326 c2226 c2288 c2375 c2387 c2175 c2246 c2431 c2132 c2476 c2076 c3155 c2525 c27 c74 c125 c3167 c226 c3300 c2296 c2393 c2342 c2440 c2443 c2487 c2498 c2546 c34 c42 c2557 c82 c2693 c144
  have c3302 := derive51_3302 z c3301 c3290 c3104 c46 c2337 c2275 c2383 c2290 c2326 c3115 c2341 c2375 c2446 c2394 c2435 c2431 c2491 c2487 c2476 c2537 c2543 c42 c3112
  have c3303 := derive51_3303 z c3298 c3290 c3104 c46 c3301 c3302 c2281 c2287 c2225 c2340 c2384 c2331 c2188 c2293 c2433 c2376 c2246 c3149 c2425
  have c3304 := derive51_3304 z c3165 c2376 c2425 c2436 c2488 c2533 c2544 c42 c2557 c2693 c2890 c144 c2745 c196 c139 c2967 c242
  have c3305 := derive51_3305 z c2491 c3304 c2484 c2435 c2533 c2544 c2426 c2379 c42 c2557 c2475 c2373 c2418 c2693 c144 c2467 c86 c2523 c2527 c25
  have c3306 := derive51_3306 z c3290 c3298 c2184 c3303 c2238 c2296 c3165 c3104 c46 c2276 c2231 c2188 c2246 c2341 c2288 c2394 c2383 c2442 c2491 c3304 c2330 c3305 c2436 c2380 c2432 c2367 c2488 c2732 c2423 c2534 c2468 c29 c2517 c134 c26 c84
  have c3307 := derive51_3307 z c3303 c3290 c3306 c2337 c2282 c2287
  have c3308 := derive51_3308 z c3307 c3290 c3298 c2184 c3303 c2238 c2296 c2338 c2282 c2325 c2381 c2426 c2475 c3104 c46 c2393 c2334 c2388 c2446 c2440 c2492 c2541 c3107 c2538
  have c3309 := derive51_3309 z c3298 c3290 c3165 c3104 c46 c2184 c3303 c2238 c2296 c3307 c2334 c2338 c2393 c2282 c2232 c2325 c2176 c2381 c2136 c2125 c2426 c2082 c2475 c2026 c1975 c3308 c2434 c2390 c2483 c2341 c2444 c3110 c2543 c36 c2531 c2246 c2558 c3112 c96 c88 c22 c73 c2143 c2192 c196 c131 c2089 c2093 c241 c187 c176 c2896 c2039 c2047 c237 c281 c1996 c1986 c290 c293 c2859 c326 c1942 c1938 c1932 c346 c340 c2895 c387 c1891 c1884 c3032 c392 c443 c431 c1833 c1845 c1825 c438 c476 c525 c1796 c1785 c1782 c484 c494 c1741 c2814 c1736 c3028 c533 c2867 c542 c1646 c1693 c1675 c634 c581 c1592 c1541 c1639 c1632 c1576 c643 c626 c1586 c1525 c690 c698 c675 c1536 c1482 c740 c746 c731 c1493 c1489 c1436 c1426 c796 c787 c776 c1447 c1396 c1386 c1375 c841 c837 c1342 c1338 c1332 c893 c890 c1291 c1284 c1233 c1276 c1225 c946 c1245 c1196 c1185 c1182 c992 c1093 c1136
  have c3310 := derive51_3310 z c3290 c3309 c2234 c3298 c3165 c3104 c46 c2334 c2289 c2286 c3115 c3116 c2245 c2341 c2338 c2393 c2143 c2192 c2390 c2282 c2326 c2446 c2226 c2375 c2492 c2541 c2175 c2431 c2561 c3107 c39 c96 c2132 c2135 c2476 c145 c196 c2076 c2025 c2086 c2093 c2525 c241 c2039 c2047 c27 c74 c1996 c1989 c1982 c125 c3167 c1942 c1926 c1936 c226 c188 c1891 c1875 c1886 c275 c234 c283 c1832 c1843 c1839 c294 c335 c346 c331 c1786 c1776 c1796 c391 c387 c376 c1736 c1725 c1742 c440 c443 c425 c1693 c1682 c1688 c490 c496 c481 c526 c2750 c1626 c1575 c1634 c1645 c537 c2867 c542 c587 c631 c1583 c1592 c1541 c640 c643 c687 c676 c1532 c1535 c698 c740 c746 c725 c1486 c1476 c1425 c1493 c796 c788 c781 c826 c1439 c1382 c1447 c841 c834 c875 c1396 c1326 c1342 c1389 c894 c883 c935 c1291 c1336 c942 c931 c1286 c987 c1243 c1239 c1043 c1196 c1142
  have c3311 := derive51_3311 z c3310 c3290 c2340 c3309 c2289 c2341 c2394 c2442 c2491 c2384 c2433 c2293 c3149 c2486 c2544 c2557 c3165 c2744 c196 c242 c291 c2534 c29 c134 c84 c3059 c2337 c2475 c2525 c2836 c24 c80 c19 c132 c66 c182 c232 c117 c173 c238 c288 c218 c267 c2757 c344 c333 c279 c330 c323 c392 c386 c376 c368 c417 c434 c477 c3096 c494 c535
  have c3312 := derive51_3312 z c3310 c3309 c3290 c3165 c2340 c2289 c2384 c2293 c2341 c2433 c2394 c3149 c2442 c2486 c2491 c2534 c2544 c29 c2557 c3059 c134 c2744 c84 c196 c242 c291 c3311 c22 c26 c80 c2528 c132 c14 c182 c232 c65 c238 c288 c123 c168 c2757 c344 c333 c217 c273 c392 c280 c318 c367 c2859 c326 c423 c438 c386 c3096 c494 c427 c535 c479
  have c3313 := derive51_3313 z c82 c35 c32 c2557 c28 c146 c86
  have c3314 := derive51_3314 z c2558 c3112 c96 c145
  have c3315 := derive51_3315 z c3314 c2557 c2744 c144 c3162
  have c3316 := derive51_3316 z c3310 c3312 c2383 c3104 c46 c2543 c2484 c3114 c2439
  have c3317 := derive51_3317 z c3104 c3315 c3310 c3312 c2383 c3165 c46 c2558 c2744 c2745 c196 c139 c242 c291 c3316 c3313 c2533 c84 c2487 c22 c26 c80 c2530 c132 c13 c182 c232 c2730 c238 c288 c326 c344 c333 c382 c392 c385 c438 c3096 c484 c533
  have c3318 := derive51_3318 z c3104 c3315 c3310 c3312 c2383 c46 c3317 c2557 c143 c3152 c87 c35 c42 c2484 c2538
  have c3319 := derive51_3319 z c3104 c3315 c3310 c3312 c2383 c46 c2557 c143 c3152 c87 c35 c42 c2546 c2484 c2491 c2439
  have c3320 := derive51_3320 z c3104 c3319 c2561 c2558 c3316 c2545 c2492 c3165 c3315 c2744 c139 c3318 c3310 c32 c2534 c2526 c2435 c2475
  have c3321 := derive51_3321 z c3310 c3312 c2383 c3318 c3319 c2558 c3316 c3320 c3155 c2533 c2482 c2436
  have c3322 := derive51_3322 z c3321 c2533 c29 c2732 c2482 c2375 c2436 c2383 c2485 c2332 c3114 c2442 c2276 c98 c2493 c2343 c2391 c2225 c2545 c2297 c2340 c2558 c3112 c94 c2284 c87 c191 c2233 c2244 c134 c183 c239 c2196 c2182 c3273 c243 c284 c2142 c2126 c3292 c2134 c295 c333 c345 c2091 c2083 c2895 c389 c396 c2040 c2043 c2032 c434 c483 c442 c491 c1994 c1984 c1976 c539 c543 c1944 c1933 c1925 c595 c584 c1890 c1896 c1882 c696 c648 c1834 c2762 c1842 c1826 c742 c689 c1743 c1791 c1775 c1732 c791 c734 c783 c1697 c1740 c1676 c839 c843 c2806 c2810 c1684 c2819 c884 c895 c1398 c1644 c933 c948 c1590 c996 c989 c1534 c1483 c1042 c1091 c1034 c1083 c1440 c1139 c1143 c1384 c1333 c1195 c1296
  have c3323 := derive51_3323 z c3321 c134 c183 c3315 c3156 c98 c2493 c38 c2544 c2558 c94 c2442 c243 c191 c2343 c2391 c239 c2297 c2340 c284 c295 c2284 c333 c345 c2895 c2233 c2244 c389 c396 c2196 c3273 c434 c483 c442 c491 c2142 c2134 c539 c543 c2091 c2083 c595 c584 c2040 c2043 c696 c648 c1994 c1984 c742 c689 c1944 c1933 c791 c734 c783 c1890 c1896 c839 c843 c1834 c2762 c1842 c884 c895 c1743 c1791 c933 c948 c1697 c996 c989 c2810 c1042 c1091 c1034 c1083 c1139 c1143 c2612 c1195 c1233 c1296
  have c3324 := derive51_3324 z c484 c533
  have c3325 := derive51_3325 z c383 c3324 c436 c540 c376 c380 c583 c487 c330 c367 c636 c482 c423 c580 c468 c517
  have c3326 := derive51_3326 z c3321 c2533 c29 c3322 c2487 c2525 c2383 c3323 c84 c87 c80 c2693 c3112 c37 c3156 c132 c2557 c2545 c182 c2890 c147 c2745 c198 c2503 c232 c240 c246 c288 c282 c296 c334 c341 c394 c383 c442 c491 c3325 c596 c2627 c484 c488 c436 c432 c376
  have c3327 := derive51_3327 z c3321 c2744 c3059 c198 c2724 c189 c290 c287 c84 c87 c292 c22 c80 c147 c341 c132 c446 c182 c488 c282 c432 c376
  have c3328 := derive51_3328 z c3327 c2557 c3112 c87 c134 c183 c3315 c290 c243
  have c3329 := derive51_3329 z c333 c436 c3328
  have c3330 := derive51_3330 z c3321 c438 c432 c392 c488 c341 c447 c295 c150 c242 c191 c2557 c94
  have c3331 := derive51_3331 z c3329 c334 c389 c386 c283 c3330 c382 c2859 c275 c232 c176 c125 c22 c80
  have c3332 := derive51_3332 z c284 c233 c3059 c134 c2557 c87 c3112
  have c3333 := derive51_3333 z c3059 c234 c2557 c183 c3112 c87
  have c3334 := derive51_3334 z c3333 c2557 c3112 c87 c134 c145 c239 c191
  have c3335 := derive51_3335 z c3321 c3332 c3333 c3334 c2744 c2724 c189 c84 c87 c22 c147 c101 c80 c246 c132 c182 c288 c232
  have c3336 := derive51_3336 z c3335 c484 c3331
  have c3337 := derive51_3337 z c3321 c333 c3333 c3334 c290 c2744 c2890 c198 c292 c248 c341 c634 c98 c446 c394 c589 c491 c2627 c592
  have c3338 := derive51_3338 z c3321 c534 c3337 c334 c389 c440 c283 c391 c348 c292 c241 c3096
  have c3339 := derive51_3339 z c3321 c353 c2562
  have c3340 := derive51_3340 z c441 c443 c392 c3339
  have c3341 := derive51_3341 z c3338 c533 c490 c487 c3340 c389 c333 c439 c436 c3333 c3334 c491 c431 c287 c2890 c3325 c326
  have c3342 := derive51_3342 z c3335 c3336 c3341
  have c3343 := derive51_3343 z c3321 c2744 c2886 c198 c240
  have c3344 := derive51_3344 z c3321 c29 c3326 c3342 c3335 c383 c434 c483 c334 c283 c2533 c491 c539 c584 c633 c3343 c2557 c3112 c43 c87 c2544 c3315 c2442 c2490 c98 c543 c2391 c2383 c595 c645 c2340 c2343 c696 c689 c2284 c2294 c742 c734 c783 c2233 c2244 c791 c843 c2196 c3273 c839 c2142 c2134 c884 c895 c2091 c2083 c933 c948 c2040 c2043 c996 c989 c1994 c1984 c1042 c1091 c1034 c1083 c1944 c1933 c1139 c1143 c1890 c1896 c2612 c1195 c1233 c1834 c2762 c1842 c1296 c1743 c1791 c2810 c1697
  have c3345 := derive51_3345 z c3321 c198 c2744
  have c3346 := derive51_3346 z c241 c3345
  have c3347 := derive51_3347 z c292 c3346
  have c3348 := derive51_3348 z c3321 c348 c3347
  have c3349 := derive51_3349 z c391 c3348
  have c3350 := derive51_3350 z c442 c3349
  have c3351 := derive51_3351 z c3344 c3350
  have c3352 := derive51_3352 z c3321 c150 c2562
  have c3353 := derive51_3353 z c3352 c3321 c98
  have c3354 := derive51_3354 z c3352 c291 c243 c240 c2558 c2744 c184 c38 c144
  have c3355 := derive51_3355 z c3352 c2533 c29 c3326 c3335 c3342 c383 c334 c283 c3351 c2493 c396 c3354 c295 c246 c191 c2557 c94
  have c3356 := derive51_3356 z c3353 c3321 c3352 c2533 c29 c3355 c2496 c2439 c3107 c37 c2541 c2383 c2557 c146 c2444 c2346 c2890 c3059 c3345 c246 c134 c2394 c2292 c3347 c341 c239 c2886 c2881 c2340 c2241 c284 c333 c446 c498 c2284 c434 c2233 c483 c2193 c2190 c3060 c546 c539 c2147 c2134 c693 c641 c584 c2083 c2094 c689 c2046 c3281 c2040 c734 c783 c745 c1992 c1941 c1893 c1984 c795 c846 c1890 c1847 c839 c892 c1834 c2762 c1746 c884 c941 c1794 c1692 c933 c989 c1740 c1641 c993 c1034 c1083 c1045 c1684 c1095 c1146 c1633 c1139 c1192 c1593 c1590 c2612 c1233 c1547 c1534 c1483 c1293 c1494 c1446 c1392
  have c3357 := derive51_3357 z c3107 c2541
  have c3358 := derive51_3358 z c3352 c3353 c3321 c29 c2533 c3356 c2434 c2487 c2490 c3357 c2496 c2544 c2393 c2438 c2441 c2557 c91 c38 c2426 c2375 c2481 c2389 c2890 c3059 c246 c144 c2332 c2526 c2339 c2346 c3347 c341 c84 c2276 c79 c2286 c2292 c3354 c2225 c126 c2236 c2243 c2182 c175 c2193 c2189 c2136 c2126 c3292 c2147 c2086 c2096 c2038 c2032 c2046 c1984 c1976 c1991 c1945 c1933 c1925 c2835 c1892 c1885 c1882 c1836 c1826 c1789 c1793 c1775 c1732 c1746 c2826 c1676 c1692 c1643 c2819 c1625 c1582 c1593 c1589 c1526 c1547 c2822 c1539 c1486 c1475 c1432 c1496 c1446 c1438 c1376 c1384 c1333 c1325 c1345 c1296 c1285 c1282 c1226 c1241 c1236 c1186 c1175 c1193 c231 c1146 c1132 c1139 c2737 c276 c287 c2942 c1092 c1086 c1076 c337 c390 c1041 c993 c1025 c393 c381 c446 c440 c989 c947 c982 c426 c492 c939 c926 c487 c475 c541 c889 c896 c875 c538 c531 c846 c838 c584 c594 c576 c625 c791 c740 c642 c685
  have c3360 := derive51_3360 z c3353 c3358 c30 c81 c2558 c3112 c93 c139 c192 c184 c3346 c233 c289 c293 c334 c2895 c3348 c383 c395 c446 c439 c492 c484 c3324 c541 c634 c589
  have c3361 := derive51_3361 z c3353 c81 c3360 c2557 c2744 c2890 c3345 c139 c184 c2886 c233 c245 c2723 c3350 c296 c289 c342 c334 c444 c439 c484 c3324 c545 c634 c589
  have c3362 := derive51_3362 z c30 c3361
  have c3363 := derive51_3363 z c3358 c3362
  have c3364 := derive51_3364 z c189 c2745
  have c3365 := derive51_3365 z c133 c3364 c2557 c3112 c93 c145
  have c3366 := derive51_3366 z c3363 c82 c3365
  have c3367 := derive51_3367 z c3363 c3366 c3321 c3352 c3353 c2557 c94 c138 c35 c2546 c3112 c43 c2492 c2441 c2539 c191 c88 c234 c244 c187 c2671 c2667 c283 c3347 c341 c126 c181 c21 c275 c2526 c335 c331 c2486 c2475 c393 c3067 c3092 c376 c2432 c2438 c446 c425 c481 c2376 c2395 c2384 c492 c488 c526 c2750 c2325 c2342 c2333 c541 c534 c583 c631 c2282 c2291 c2285 c594 c676 c2226 c2236 c2243 c642 c635 c725 c2186 c2175 c2196 c691 c687 c2132 c2138 c2142 c740 c743 c2076 c2025 c2084 c2091 c790 c781 c798 c2045 c2033 c846 c837 c826 c1992 c1941 c1985 c1982 c892 c887 c875 c1926 c1936 c941 c931 c938 c1875 c1886 c1893 c976 c994 c984 c1832 c1839 c1847 c1025 c1042 c1091 c1033 c1786 c1776 c1796 c1081 c1085 c1746 c1736 c1725 c1137 c1126 c1143 c1691 c1682 c1688 c1196 c1190 c1175 c1626 c1575 c1634 c1645 c1242 c1238 c1592 c1291 c1284 c1535 c1344 c1493 c1392
  have c3368 := derive51_3368 z c3363 c3366 c3321 c3353 c3352 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c94 c191 c88 c138 c3367 c243 c188 c240 c175 c125 c296 c290 c231 c80 c342 c2737 c276 c22 c2525 c3349 c388 c337 c2488 c2732 c2482 c434 c444 c381 c2434 c2383 c2375 c483 c492 c426 c2395 c2346 c2332 c2335 c543 c475 c2291 c2276 c2286 c535 c531 c2225 c2236 c2243 c593 c590 c576 c625 c2182 c2196 c2189 c648 c640 c681 c2136 c2126 c3292 c2142 c690 c696 c726 c775 c2093 c2086 c2032 c746 c737 c787 c831 c2043 c2039 c1976 c791 c843 c876 c1986 c1925 c1936 c840 c925 c1946 c1888 c890 c896 c2762 c937 c942 c2828 c981 c993 c988 c1026 c1034 c1083 c1044 c1075 c1143 c1092 c1135 c1193 c1190 c1296 c1240
  have c3369 := derive51_3369 z c3363 c3366 c3321 c3353 c3352 c2557 c94 c191 c3368 c3112 c88 c184 c233 c296 c244 c341 c137 c35 c2546 c43 c2492 c2441 c2539 c394 c334 c338 c3067 c3092 c286 c446 c3074 c326 c2859 c282 c492 c431 c226 c541 c487 c525 c132 c537 c581 c74 c593 c590 c637 c626 c21 c2532 c648 c687 c696 c675 c2486 c2476 c746 c738 c731 c2425 c2436 c791 c784 c833 c776 c2393 c2389 c2382 c844 c896 c825 c2339 c2346 c2326 c941 c885 c881 c2286 c2292 c2275 c937 c926 c2243 c3291 c2238 c993 c990 c975 c2176 c2184 c2133 c2195 c1046 c1040 c1031 c2125 c2093 c2142 c1092 c1087 c1076 c2085 c2082 c1141 c1137 c1125 c2043 c2039 c2026 c1193 c1190 c1181 c1226 c1997 c1986 c1975 c1248 c1240 c1275 c2897 c1946 c1932 c1296 c1290 c1338 c1331 c1896 c1841 c3032 c1886 c1342 c1384 c1376 c1825 c1836 c1391 c1433 c2768 c1425 c1789 c1793 c1496 c1485 c1746 c2814 c1584 c1692 c1593
  have c3370 := derive51_3370 z c3321 c3363 c3366 c3353 c3352 c3369 c3350 c491 c2557 c94 c191 c3368 c3112 c88 c184 c233 c296 c393 c137 c35 c2546 c43 c2492 c2441 c2539 c286 c384 c3093 c337 c281 c332 c180 c176 c131 c230 c79 c217 c167 c273 c27 c124 c318 c2531 c2666 c66 c13 c379 c367 c2488 c2481 c2430 c2473 c423 c430 c2434 c2383 c2417 c468 c517 c486 c476 c525 c2395 c2346 c2380 c2374 c573 c534 c583 c544 c2291 c2337 c2326 c2318 c618 c667 c577 c592 c641 c2284 c2275 c2267 c632 c635 c690 c2233 c2245 c2227 c2224 c682 c693 c740 c746 c2196 c2185 c2181 c2168 c732 c723 c792 c2141 c2131 c2138 c2117 c2074 c782 c788 c768 c817 c841 c838 c2840 c2084 c2095 c2080 c2018 c829 c873 c880 c894 c883 c1991 c2033 c2026 c1967 c918 c926 c942 c936 c1987 c1975 c1927 c967 c975 c991 c984 c2955 c1945 c1883 c1924 c1027 c1023 c1033 c1044 c1892 c1841 c1878 c1082 c1085 c1068 c1092 c1835 c1138 c1132 c1143 c2606 c1167 c1789 c1793 c1184 c1233 c1194 c1180 c1746 c2921 c1739 c1293 c1242 c1226 c1692 c1634 c1286 c1641 c1595 c1344 c1542 c1441 c1392
  have c3371 := derive51_3371 z c3363 c3366 c3321 c3353 c3352 c2557 c94 c191 c3368 c3112 c88 c184 c233 c296 c3369 c393 c3370 c383 c436 c487 c482 c431 c534 c583 c3350 c491 c544 c592 c641 c35 c2546 c43 c2492 c2441 c2539 c137 c244 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2395 c2383 c2346 c2291 c2481 c693 c636 c690 c580 c576 c632 c740 c746 c530 c682 c792 c567 c517 c732 c841 c623 c474 c782 c788 c668 c418 c838 c717 c378 c894 c883 c773 c276 c2628 c942 c829 c818 c179 c174 c991 c879 c867 c923 c118 c935 c932 c979 c968 c65 c20 c988 c1029 c1017 c2518 c2735 c1034 c1083 c1044 c1080 c1073 c2430 c2424 c1143 c1092 c1136 c1126 c1118 c2376 c2368 c1194 c2612 c1233 c1175 c1167 c2337 c2325 c2317 c1242 c1293 c1227 c1223 c1268 c2284 c2277 c2274 c1285 c1282 c1317 c2233 c2245 c2228 c2218 c1343 c1340 c1332 c2196 c2185 c2181 c2167 c1398 c1390 c1440 c1382 c1432 c1373 c2141 c2131 c2138 c2124 c2068 c1446 c1496 c1488 c1482 c1418 c1467 c2840 c2084 c2095 c2078 c2028 c1541 c1534 c1530 c1991 c2033 c1985 c1583 c1576 c1981 c1939 c1646 c1625 c1636 c1931 c1896 c1688 c1881 c1733 c1838
  have c3373 := derive51_3373 z c3353 c3352 c3321 c3366 c3363 c2557 c35 c3112 c43 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2481 c2546 c2488 c2430 c2378 c2418 c2467 c2523 c14 c65 c123 c168 c179 c229
  have c3374 := derive51_3374 z c3352 c3363 c3366 c2557 c3112 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c35 c27 c2531 c180 c229 c168 c117 c72 c14 c2517 c2474
  have c3375 := derive51_3375 z c3363 c3366 c3353 c3352 c2557 c94 c191 c3368 c3112 c88 c184 c233 c296 c3369 c393 c3370 c383 c431 c244 c285 c380 c328 c368 c417 c473 c518 c529 c579
  have c3376 := derive51_3376 z c3321 c3366 c3363 c3353 c3352 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2395 c2383 c2346 c2291 c2245 c2192 c2141 c2234 c3295 c2180 c2137 c2126 c3292 c2095 c2084 c2035 c2042 c1991 c2024 c2027 c1978 c1968 c1985 c1931 c1917 c1939 c1943 c1881 c1874 c1896 c1889 c1842 c1838 c1831 c1818 c1791 c1784 c1778 c1767 c1733 c1745 c1730 c1724 c1668 c1692 c1687 c1676 c1617 c1641 c1634 c1625 c1574 c1583 c1595 c1577 c1518 c1528 c1467 c1542 c1488 c1430
  have c3377 := derive51_3377 z c3321 c3366 c3363 c3352 c3353 c3369 c3350 c491 c544 c592 c641 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2395 c2481 c233 c296 c393 c383 c436 c534 c487 c583 c431 c482 c3371 c2746 c635 c694 c684 c791 c733 c3375 c275 c378 c2659 c3374 c373 c2428 c418 c3373 c467 c2380 c2335 c2331 c530 c523 c2367 c2281 c625 c568 c2324 c617 c2268 c2217 c677 c673 c2228 c2174 c718 c729 c2118 c767 c782 c785 c2067 c823 c832 c843 c840 c879 c868 c890 c896 c938 c932 c917 c942 c984 c980 c973 c991 c1033 c1044 c1026 c1018 c1092 c1086 c1075 c1067 c1141 c1134 c1127 c1123 c1183 c1194 c2607 c1179 c1232 c1217 c1235 c1282 c1273 c1329 c3376 c2288
  have c3378 := derive51_3378 z c3321 c3366 c3363 c3352 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2395 c2291 c2481 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2380 c2430 c2325 c2288 c2245 c2337 c2233 c2196 c2141 c2796 c2187 c2134 c2083 c2046 c2095 c1991 c3350 c491 c544 c592 c641 c383 c3324 c2627 c694 c2746 c791 c2279 c2176 c2228 c2274 c2223 c2322 c2125 c2372 c2309 c2359 c2266 c2415 c3003 c2676 c2170 c2159 c221 c2122 c2116 c2638 c2079 c2068 c2060 c327 c272 c324 c2026 c2037 c2017 c2009 c426 c259 c374 c1975 c1984 c1969 c1966 c475 c315 c360 c1945 c1933 c1927 c1923 c1910 c421 c409 c2835 c1892 c1885 c1881 c1873 c1859 c472 c465 c1838 c1831 c1823 c1816 c518 c567 c528 c510 c1795 c1784 c1780 c1773 c1760 c586 c576 c625 c2636 c559 c1742 c1733 c1726 c1720 c1709 c683 c2919 c844 c619 c615 c660 c1691 c1687 c1675 c1672 c1666 c892 c677 c674 c724 c709 c2832 c3196 c1634 c1629 c1618 c1610 c735 c732 c774 c765 c810 c1493 c1583 c2831 c1567 c1559 c1516 c834 c782 c824 c830 c871 c859 c1484 c1525 c1519 c1460 c1470 c883 c935 c922 c915 c960 c1477 c1420 c1409 c1430 c984 c925 c978 c968 c1009 c1376 c1372 c1033 c2947 c1069 c1325 c1318 c1086 c1127 c1226 c1279
  have c3379 := derive51_3379 z c3366 c3363 c3321 c3352 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2481 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2380 c2430 c2325 c2288 c2337 c2233 c2796 c2187 c2134 c2395 c2291 c2245 c2196 c2141 c2095 c2083 c2046 c3378 c2175 c3202 c1991 c3238 c1934 c2035 c2277 c2268 c2370 c1945 c1892 c1841 c3350 c491 c544 c592 c641 c383 c3324 c2627 c694 c2746 c791 c2127 c2761 c2172 c2798 c2026 c2078 c2365 c2259 c1975 c2073 c2410 c2160 c2459 c2109 c2515 c2066 c6 c57 c2020 c2010 c115 c1970 c1959 c160 c209 c1927 c1923 c1916 c1860 c221 c272 c265 c1885 c1881 c1873 c1820 c1809 c318 c2791 c328 c359 c1838 c1831 c1780 c1773 c1766 c367 c425 c419 c415 c1795 c1784 c1726 c1720 c1710 c2637 c477 c474 c460 c1742 c2834 c1733 c1687 c1675 c1670 c1659 c586 c576 c625 c2636 c524 c509 c1691 c2832 c3196 c1634 c1627 c1623 c1616 c683 c2919 c844 c572 c565 c1398 c1493 c1583 c2831 c1573 c1560 c618 c667 c610 c659 c1484 c1526 c1520 c1509 c678 c715 c719 c760 c1433 c1475 c1472 c1466 c1410 c736 c726 c775 c771 c809 c821 c1418 c1429 c1359 c833 c827 c865 c874 c1367 c1387 c1376 c1316 c885 c882 c921 c910 c959 c1345 c1334 c1285 c1319 c1260 c932 c980 c974 c1022 c1277 c1273 c1220 c1068 c1231 c1173
  have c3380 := derive51_3380 z c2310 c2259
  have c3381 := derive51_3381 z c3321 c3352 c3353 c1036 c2771 c1084 c1398 c1133 c2941
  have c3382 := derive51_3382 z c370 c468 c421 c416 c570 c510 c566 c616 c666 c722 c716 c817 c918 c922 c870 c866 c810
  have c3383 := derive51_3383 z c3352 c3321 c3366 c3363 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2395 c2291 c2481 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2380 c2430 c2325 c2288 c2245 c2337 c2233 c2196 c2141 c2796 c2187 c2134 c2083 c2046 c2095 c1991 c3378 c2175 c3202 c1945 c1892 c1841 c1887 c1834 c1795 c2762 c1746 c1691 c2828 c3350 c491 c544 c592 c641 c383 c3324 c2627 c694 c2746 c791 c426 c327 c2657 c2637 c586 c2636 c683 c2919 c844 c892 c941 c994 c1091 c2638 c221 c317 c160 c216 c2630 c477 c2750 c2648 c736 c833 c2933 c885 c983 c2775 c725 c775 c827 c628 c679 c876 c623 c674 c925 c3381 c978 c3382 c369 c467 c2640
  have c3384 := derive51_3384 z c3321 c3353 c3352 c3363 c3366 c2557 c3112 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c35 c27 c2531 c2523 c2473 c43 c2539 c2481 c2423 c2546 c2488 c2434 c2383 c2380 c2337 c3378 c2277 c2268 c2370 c2492 c2441 c2346 c2430 c2325 c2288 c2233 c2796 c2187 c2134 c2175 c2083 c2395 c2291 c2245 c2196 c2141 c2046 c2095 c1991 c3238 c2416 c2466 c2516 c12 c64 c3383 c116 c425 c166 c216 c2658 c272
  have c3385 := derive51_3385 z c3352 c3321 c3366 c3363 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2481 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2380 c2430 c2325 c2288 c2337 c2233 c2796 c2187 c2134 c2395 c2291 c2245 c2196 c2141 c2095 c2083 c2046 c3378 c2175 c3202 c1991 c3238 c1934 c2035 c2277 c2268 c2370 c2129 c2025 c2763 c3384 c2366 c2310 c3380 c2219 c2216 c2170
  have c3386 := derive51_3386 z c3321 c3366 c3363 c3352 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2383 c2346 c2395 c2291 c2481 c233 c296 c3369 c393 c3377 c435 c3099 c179 c275 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2380 c2430 c2325 c2288 c2245 c2337 c2233 c2196 c2141 c2796 c2187 c2134 c2083 c2046 c2095 c1991 c3378 c2175 c3202 c1945 c1892 c2277 c2268 c3238 c2370 c1934 c2035 c3385 c2127 c2761 c2172 c3379 c2026 c2078 c3380 c1975 c2073 c2160 c2109 c2066 c2020 c2010 c1970 c1959 c1927 c1923 c1916 c1860 c1885 c1881 c1873 c1820 c1809 c1838 c1831 c1780 c1773 c1766 c1784 c1726 c1720 c1710 c1733 c1687 c1675 c1670 c1659 c1634 c1627 c1623 c1616 c2831 c1573 c1560 c1526 c1509 c1475 c1472 c1429 c1325 c1376
  have c3387 := derive51_3387 z c3366 c3363 c3352 c3321 c3353 c2557 c35 c2546 c3112 c43 c2492 c2441 c2539 c88 c3368 c137 c184 c94 c191 c244 c3370 c285 c2896 c131 c79 c27 c2531 c2488 c2434 c2395 c2383 c2346 c2291 c2481 c233 c296 c3369 c393 c383 c3350 c491 c544 c592 c641 c3377 c3324 c435 c2627 c3099 c2746 c694 c275 c179 c791 c2673 c173 c123 c71 c19 c2523 c2473 c2423 c2430 c2380 c2325 c2337 c2288 c2796 c2233 c2245 c2187 c2196 c2134 c2083 c2141 c2095 c2046 c1991 c3378 c2277 c2175 c3202 c1945 c1892 c1841 c3386 c2267 c2935 c2217 c2372 c2320 c2127 c2171 c3180 c2123 c2316 c2360 c2842 c2026 c2073 c2260 c2409 c1975 c2166 c2465 c2110 c2510 c2059 c5 c2022 c2016 c63 c1968 c1960 c110 c1929 c1917 c1909 c159 c1887 c1876 c1869 c1866 c222 c1834 c2762 c1825 c1820 c1810 c268 c1795 c1746 c2828 c1777 c3248 c1759 c328 c1691 c2803 c1735 c1731 c1723 c2988 c425 c2657 c1398 c1681 c1688 c1673 c1660 c2637 c3196 c1634 c1630 c1623 c1609 c586 c2636 c1493 c1583 c1576 c1566 c1572 c1510 c683 c2919 c844 c1484 c1525 c1518 c1467 c1459 c892 c1433 c1479 c1430 c1416 c1419 c941 c1375 c1387 c1370 c994 c1345 c1334 c1323 c1091 c1292 c1283 c1280 c1241 c1195 c1237
  have c3388 := derive51_3388 z c3363 c3366 c3353 c3352 c2557 c3112 c94 c88 c191 c3368 c184 c233 c244 c296 c3369 c3350 c393 c3370 c285 c383 c3387 c484 c488 c436 c432 c325 c376
  have c3389 := derive51_3389 z c3388 c2558
  have c3390 := derive51_3390 z c3388 c2744
  have c3391 := derive51_3391 z c3388 c2890
  have c3392 := derive51_3392 z c3388 c3366 c3059
  have c3395 := derive51_3395 z c3392 c3388 c3352 c246
  have c3396 := derive51_3396 z c3395 c3347
  have c3397 := derive51_3397 z c3395 c3396 c341
  have c3398 := derive51_3398 z c3388 c3353 c3363 c3366 c146 c88
  have c3399 := derive51_3399 z c3398 c3389 c37
  have c3400 := derive51_3400 z c3398 c3388 c3390 c144
  have c3401 := derive51_3401 z c3398 c3400 c3363 c86
  have c3402 := derive51_3402 z c3399 c3396 c3392 c3395 c3354
  have c3403 := derive51_3403 z c3400 c3390 c3366 c140
  have c3410 := derive51_3410 z c3400 c3389 c3363 c3399 c3353 c3352 c3321 c2381 c2426 c2475 c3313 c2543 c2539 c2489 c2496 c2393 c2442 c2388 c2334 c2345 c2283 c3285 c2243 c2184 c2193 c2136 c2147 c2089 c1986 c2036
  have c3416 := derive51_3416 z c3352 c3399 c3389 c2492 c2496 c2545 c2484
  have c3424 := derive51_3424 z c3353 c3389 c2489 c2543
  have c3425 := derive51_3425 z c3363 c2433 c2534 c3424
  have c3428 := derive51_3428 z c3366 c3389 c3363 c3399 c3401 c3425 c34 c2539 c21 c2436 c2476 c2532
  have c3429 := derive51_3429 z c3353 c3400 c3366 c3363 c3425 c3416 c3428 c3313 c32 c2534 c2526 c2435 c2475
  have c3430 := derive51_3430 z c3363 c3366 c3398 c3353 c3429 c2334 c3173 c2283 c3416 c2386 c2389 c2393 c2382 c2345 c2326 c2292 c2275 c2235 c2176 c2186 c3410
  have c3431 := derive51_3431 z c3399 c3363 c2483 c2539
  have c3432 := derive51_3432 z c3429 c2434 c3431
  have c3433 := derive51_3433 z c3432 c3416
  have c3434 := derive51_3434 z c3433 c3353 c3429 c2393
  have c3436 := derive51_3436 z c3403 c3401 c3392 c3402 c3396 c3397 c3353 c3391 c3167 c125 c226 c287 c275 c338 c331 c394 c3093 c376 c425 c3350 c481 c491 c2750 c537 c596 c638
  have c3438 := derive51_3438 z c3400 c3401 c3395 c3392 c3402 c3396 c3397 c131 c176 c2896 c288 c281 c2859 c334 c383 c326 c394 c431 c435 c487
  have c3439 := derive51_3439 z c3401 c3392 c3402 c3397 c3388 c3396 c3403 c3438 c3167 c125 c226 c287 c275 c338 c394 c384 c3350 c2754
  have c3440 := derive51_3440 z c3439 c3436
  have c3442 := derive51_3442 z c3440 c3401 c74
  have c3443 := derive51_3443 z c3440 c3401 c3400 c131
  have c3444 := derive51_3444 z c3442 c3401 c21
  have c3445 := derive51_3445 z c3442 c3366 c3363 c32
  have c3446 := derive51_3446 z c3443 c3440 c176
  have c3447 := derive51_3447 z c3443 c3440 c2896
  have c3448 := derive51_3448 z c3444 c3445 c3442 c2532
  have c3449 := derive51_3449 z c3445 c3353 c3389 c2543
  have c3451 := derive51_3451 z c3447 c3392 c3395 c288
  have c3452 := derive51_3452 z c3447 c3446 c3402 c281
  have c3453 := derive51_3453 z c3447 c3452 c2859
  have c3454 := derive51_3454 z c3448 c3444 c2476
  have c3455 := derive51_3455 z c3448 c3454 c2425
  have c3456 := derive51_3456 z c3449 c3433 c2442
  have c3457 := derive51_3457 z c3451 c3402 c334
  have c3458 := derive51_3458 z c3451 c3457 c383
  have c3459 := derive51_3459 z c3452 c3447 c326
  have c3460 := derive51_3460 z c3455 c3454 c3429 c2382
  have c3461 := derive51_3461 z c3455 c3432 c3456 c2388
  have c3462 := derive51_3462 z c3457 c3397 c3396 c394
  have c3463 := derive51_3463 z c3458 c3353 c3397 c446
  have c3464 := derive51_3464 z c3458 c3439 c484
  have c3465 := derive51_3465 z c3459 c3453 c3458 c431
  have c3466 := derive51_3466 z c3460 c3455 c2326
  have c3467 := derive51_3467 z c3461 c3429 c2334
  have c3468 := derive51_3468 z c3461 c3456 c3434 c2345
  have c3469 := derive51_3469 z c3463 c3462 c491
  have c3470 := derive51_3470 z c3463 c3352 c3439 c543
  have c3471 := derive51_3471 z c3465 c3453 c476
  have c3472 := derive51_3472 z c3465 c3471 c525
  have c3473 := derive51_3473 z c3466 c3460 c2275
  have c3474 := derive51_3474 z c3467 c3461 c2283
  have c3475 := derive51_3475 z c3468 c3434 c2292
  have c3476 := derive51_3476 z c3468 c3475 c2241
  have c3477 := derive51_3477 z c3469 c3464 c3439 c540
  have c3478 := derive51_3478 z c3472 c3471 c3477 c581
  have c3479 := derive51_3479 z c3472 c3478 c626
  have c3480 := derive51_3480 z c3474 c3454 c3460 c3291
  have c3481 := derive51_3481 z c3475 c3467 c3473 c2235
  have c3482 := derive51_3482 z c3477 c3469 c3353 c596
  have c3483 := derive51_3483 z c3477 c3439 c3470 c590
  have c3484 := derive51_3484 z c3479 c3478 c675
  have c3485 := derive51_3485 z c3479 c3391 c3483 c687
  have c3486 := derive51_3486 z c3480 c3473 c2176
  have c3487 := derive51_3487 z c3481 c3474 c3480 c2186
  have c3488 := derive51_3488 z c3481 c3487 c3486 c2136
  have c3489 := derive51_3489 z c3481 c3352 c3475 c2193
  have c3490 := derive51_3490 z c3482 c3470 c642
  have c3491 := derive51_3491 z c3482 c3352 c3391 c693
  have c3492 := derive51_3492 z c3484 c3485 c3479 c731
  have c3493 := derive51_3493 z c3485 c3391 c3491 c740
  have c3494 := derive51_3494 z c3485 c3490 c3353 c743
  have c3495 := derive51_3495 z c3486 c3480 c2125
  have c3496 := derive51_3496 z c3488 c3486 c3495 c2082
  have c3497 := derive51_3497 z c3489 c3321 c3476 c2147
  have c3498 := derive51_3498 z c3489 c3353 c3488 c2096
  have c3499 := derive51_3499 z c3492 c3484 c776
  have c3500 := derive51_3500 z c3493 c3494 c3485 c790
  have c3501 := derive51_3501 z c3494 c3321 c3491 c798
  have c3502 := derive51_3502 z c3495 c3496 c2026
  have c3503 := derive51_3503 z c3497 c3487 c3488 c2089
  have c3504 := derive51_3504 z c3497 c3352 c3503 c2046
  have c3505 := derive51_3505 z c3498 c3504 c1991
  have c3506 := derive51_3506 z c3499 c3500 c3493 c837
  have c3507 := derive51_3507 z c3499 c3492 c825
  have c3508 := derive51_3508 z c3500 c3352 c3494 c846
  have c3509 := derive51_3509 z c3502 c3496 c1975
  have c3510 := derive51_3510 z c3502 c3432 c3461 c3496 c3480 c3430
  have c3511 := derive51_3511 z c3503 c3496 c3488 c2036
  have c3512 := derive51_3512 z c3506 c3353 c3501 c896
  have c3513 := derive51_3513 z c3507 c3500 c3508 c888
  have c3514 := derive51_3514 z c3507 c3506 c3499 c881
  have c3515 := derive51_3515 z c3510 c3505 c3503 c2897
  have c3516 := derive51_3516 z c3510 c3504 c3353 c1943
  have c3517 := derive51_3517 z c3510 c3509 c3502 c1932
  have c3518 := derive51_3518 z c3511 c3495 c3517 c3032
  have c3519 := derive51_3519 z c3512 c3508 c941
  have c3520 := derive51_3520 z c3513 c3506 c934
  have c3521 := derive51_3521 z c3513 c3520 c983
  have c3522 := derive51_3522 z c3514 c3507 c926
  have c3523 := derive51_3523 z c3515 c3352 c3505 c1896
  have c3524 := derive51_3524 z c3516 c3510 c3515 c1889
  have c3525 := derive51_3525 z c3516 c3523 c1842
  have c3526 := derive51_3526 z c3518 c3517 c1825
  have c3527 := derive51_3527 z c3519 c3520 c3512 c994
  have c3528 := derive51_3528 z c3521 c3353 c3519 c1046
  have c3529 := derive51_3529 z c3522 c3514 c975
  have c3530 := derive51_3530 z c3524 c3518 c3515 c1836
  have c3531 := derive51_3531 z c3525 c3523 c1791
  have c3532 := derive51_3532 z c3525 c3524 c3526 c1788
  have c3533 := derive51_3533 z c3527 c3528 c1091
  have c3534 := derive51_3534 z c3529 c3527 c3520 c1035
  have c3535 := derive51_3535 z c3529 c3522 c3521 c1031
  have c3536 := derive51_3536 z c3530 c3526 c3518 c1782
  have c3537 := derive51_3537 z c3531 c3525 c3532 c1745
  have c3538 := derive51_3538 z c3532 c3530 c1734
  have c3539 := derive51_3539 z c3535 c3521 c3534 c1087
  have c3540 := derive51_3540 z c3535 c3529 c1076
  have c3541 := derive51_3541 z c3536 c3518 c3028
  have c3542 := derive51_3542 z c3536 c3541 c1675
  have c3543 := derive51_3543 z c3537 c3531 c1692
  have c3544 := derive51_3544 z c3538 c3532 c1683
  have c3545 := derive51_3545 z c3539 c3352 c3528 c1143
  have c3546 := derive51_3546 z c3539 c3534 c3533 c1140
  have c3547 := derive51_3547 z c3540 c3535 c1125
  have c3549 := derive51_3549 z c3542 c3538 c3543 c1635
  have c3550 := derive51_3550 z c3543 c3537 c1641
  have c3552 := derive51_3552 z c3546 c3545 c3539 c1190
  have c3553 := derive51_3553 z c3547 c3540 c3546 c1181
  have c3555 := derive51_3555 z c3549 c3352 c3543 c1593
  have c3556 := derive51_3556 z c3549 c3544 c3550 c1589
  have c3558 := derive51_3558 z c3553 c3552 c3546 c1237
  have c3563 := derive51_3563 z c3555 c3550 c3549 c3544 c3353 c3352 c3321 c2822
  have c3564 := derive51_3564 z c3555 c3556 c3549 c1539
  have c3567 := derive51_3567 z c3563 c3558 c3520 c3528 c3533 c3545 c3546 c3353 c2942
  have c3568 := derive51_3568 z c3564 c3555 c3353 c1496
  have c3572 := derive51_3572 z c3568 c3567 c3321 c3563 c1398
  exact c3572
