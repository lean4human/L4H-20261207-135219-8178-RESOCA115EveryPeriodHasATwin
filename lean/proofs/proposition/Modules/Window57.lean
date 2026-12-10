import Mathlib.Data.Int.Basic
import Window57Steps1
import Window57Steps2
import Window57Steps3
import Window57Steps4
import Window57Steps5
import Window57Steps6
import Window57Steps7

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

def variableIndex57 (column : ℕ) (t : ℤ) : ℕ :=
  1 + column * 57 + (t % (if column ≥ 6 then 3 else 57)).toNat

theorem windowContradiction57 (z : ℕ → Bool)
    (ha : ∀ t : ℤ, z (variableIndex57 0 t) ||
      Bool.xor (z (variableIndex57 0 (t - 1))) (z (variableIndex57 0 (t + 1))) = true)
    (hf : ∀ t : ℤ, z (variableIndex57 7 t) ||
      Bool.xor (z (variableIndex57 7 (t - 1))) (z (variableIndex57 7 (t + 1))) = true)
    (step1 : ∀ t : ℤ, Bool.xor (z (variableIndex57 1 (t - 1)))
      (z (variableIndex57 1 (t + 1))) =
      (!(z (variableIndex57 1 t)) ||
        (z (variableIndex57 0 t) && !(z (variableIndex57 2 t)))))
    (step2 : ∀ t : ℤ, Bool.xor (z (variableIndex57 2 (t - 1)))
      (z (variableIndex57 2 (t + 1))) =
      (!(z (variableIndex57 2 t)) ||
        (z (variableIndex57 1 t) && !(z (variableIndex57 3 t)))))
    (step3 : ∀ t : ℤ, Bool.xor (z (variableIndex57 3 (t - 1)))
      (z (variableIndex57 3 (t + 1))) =
      (!(z (variableIndex57 3 t)) ||
        (z (variableIndex57 2 t) && !(z (variableIndex57 4 t)))))
    (step4 : ∀ t : ℤ, Bool.xor (z (variableIndex57 4 (t - 1)))
      (z (variableIndex57 4 (t + 1))) =
      (!(z (variableIndex57 4 t)) ||
        (z (variableIndex57 3 t) && !(z (variableIndex57 5 t)))))
    (step5 : ∀ t : ℤ, Bool.xor (z (variableIndex57 5 (t - 1)))
      (z (variableIndex57 5 (t + 1))) =
      (!(z (variableIndex57 5 t)) ||
        (z (variableIndex57 4 t) && !(z (variableIndex57 6 t)))))
    (step6 : ∀ t : ℤ, Bool.xor (z (variableIndex57 6 (t - 1)))
      (z (variableIndex57 6 (t + 1))) =
      (!(z (variableIndex57 6 t)) ||
        (z (variableIndex57 5 t) && !(z (variableIndex57 7 t)))))
    (different : z 286 ≠ z 289) : False := by
  have c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 0)).1
  have c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.1
  have c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.1
  have c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.2
  have c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 0)).1
  have c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.1
  have c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.2.1
  have c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.2.2
  have c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 0)).1
  have c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.1
  have c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.1
  have c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.1
  have c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.1
  have c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.2
  have c29 : (z 229 = true) ∨ (z 285 = true) ∨ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 0)).1
  have c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.1
  have c32 : (z 172 = true) ∨ (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.1
  have c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.1
  have c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.2.1
  have c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 0)).1
  have c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.1
  have c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.1
  have c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.1
  have c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.2.1
  have c44 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 0)).2.2.2.2.2.2.2
  have c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true) := (ruleClauses _ _ _ _ _ (step6 0)).1
  have c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true) := (ruleClauses _ _ _ _ _ (step6 0)).2.1
  have c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 1)).1
  have c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.1
  have c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.1
  have c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.2
  have c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 1)).1
  have c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.1
  have c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.1
  have c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.2
  have c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 1)).1
  have c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.1
  have c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.1
  have c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.2
  have c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.1
  have c84 : (z 173 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.1
  have c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.1
  have c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.2.1
  have c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.2.2
  have c89 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 1)).1
  have c90 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.1
  have c91 : (z 344 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.1
  have c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.1
  have c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.1
  have c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.1
  have c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.2.1
  have c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 1)).2.2.2.2.2.2.2
  have c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true) := (ruleClauses _ _ _ _ _ (step6 1)).1
  have c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true) := (ruleClauses _ _ _ _ _ (step6 1)).2.1
  have c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 2)).1
  have c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.1
  have c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.1
  have c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.2
  have c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 2)).1
  have c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.1
  have c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.1
  have c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.2
  have c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 2)).1
  have c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.1
  have c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.1
  have c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.2
  have c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 2)).1
  have c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.1
  have c135 : (z 288 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.1
  have c136 : (z 174 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.1
  have c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.1
  have c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.1
  have c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.2.1
  have c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.2.2
  have c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 2)).1
  have c142 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.1
  have c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.1
  have c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.1
  have c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.1
  have c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.2.1
  have c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true) := (ruleClauses _ _ _ _ _ (step5 2)).2.2.2.2.2.2.2
  have c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true) := (ruleClauses _ _ _ _ _ (step6 2)).2.1
  have c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true) := (ruleClauses _ _ _ _ _ (step6 2)).2.2.2.1
  have c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 3)).1
  have c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.1
  have c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.1
  have c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.2
  have c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 3)).1
  have c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.1
  have c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.1
  have c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.2
  have c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 3)).1
  have c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.1
  have c178 : (z 118 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.1
  have c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.1
  have c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.1
  have c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.1
  have c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.2
  have c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 3)).1
  have c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.1
  have c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.1
  have c186 : (z 175 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.1
  have c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.1
  have c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.1
  have c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.1
  have c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.2
  have c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 3)).1
  have c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.1
  have c193 : (z 343 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.1
  have c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.1
  have c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.2.1
  have c198 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 288 = true) := (ruleClauses _ _ _ _ _ (step5 3)).2.2.2.2.2.2.2
  have c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 4)).1
  have c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.1
  have c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.1
  have c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.2
  have c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 4)).1
  have c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.1
  have c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.1
  have c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.1
  have c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.1
  have c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.2
  have c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 4)).1
  have c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.1
  have c228 : (z 119 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.1
  have c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.1
  have c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.1
  have c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.1
  have c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.2
  have c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 4)).1
  have c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.1
  have c235 : (z 290 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.1
  have c236 : (z 176 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.1
  have c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.1
  have c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.1
  have c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.1
  have c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.2
  have c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 4)).1
  have c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.1
  have c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.1
  have c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.1
  have c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.1
  have c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.2.1
  have c248 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 289 = true) := (ruleClauses _ _ _ _ _ (step5 4)).2.2.2.2.2.2.2
  have c253 : (z 290 = true) ∨ (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true) := (ruleClauses _ _ _ _ _ (step6 4)).2.2.2.2.1
  have c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 5)).1
  have c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.1
  have c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.1
  have c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.2
  have c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 5)).1
  have c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.1
  have c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.1
  have c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.1
  have c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.2.1
  have c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.2.2
  have c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 5)).1
  have c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.1
  have c277 : (z 234 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.1
  have c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.1
  have c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.1
  have c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.1
  have c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.2
  have c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 5)).1
  have c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.1
  have c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.1
  have c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.1
  have c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.1
  have c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.1
  have c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.1
  have c290 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 233 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.2
  have c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 5)).1
  have c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.1
  have c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.1
  have c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.1
  have c295 : (z 234 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.1
  have c296 : (z 345 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.1
  have c297 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.2.1
  have c298 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 290 = true) := (ruleClauses _ _ _ _ _ (step5 5)).2.2.2.2.2.2.2
  have c302 : (z 291 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true) := (ruleClauses _ _ _ _ _ (step6 5)).2.2.2.1
  have c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 6)).1
  have c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.1
  have c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.1
  have c316 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.2
  have c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 6)).1
  have c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.1
  have c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.1
  have c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.1
  have c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.1
  have c324 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 120 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.2
  have c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 6)).1
  have c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.1
  have c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.1
  have c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.1
  have c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.1
  have c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.1
  have c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.2.1
  have c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.2.2
  have c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 6)).1
  have c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.1
  have c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.1
  have c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.1
  have c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.1
  have c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.1
  have c339 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.2.1
  have c340 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 234 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.2.2
  have c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 6)).1
  have c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.1
  have c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.1
  have c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.1
  have c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.1
  have c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.1
  have c347 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.2.1
  have c348 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 291 = true) := (ruleClauses _ _ _ _ _ (step5 6)).2.2.2.2.2.2.2
  have c352 : (z 292 = true) ∨ (z 345 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true) := (ruleClauses _ _ _ _ _ (step6 6)).2.2.2.1
  have c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 7)).1
  have c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.1
  have c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.1
  have c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.2
  have c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 7)).1
  have c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.1
  have c369 : (z 179 = true) ∨ (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.1
  have c370 : (z 65 = true) ∨ (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.1
  have c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.1
  have c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.1
  have c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.2.1
  have c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.2.2
  have c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 7)).1
  have c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.1
  have c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.1
  have c378 : (z 122 = true) ∨ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.1
  have c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.1
  have c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.1
  have c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.2.1
  have c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.2.2
  have c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 7)).1
  have c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.1
  have c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.1
  have c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.1
  have c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.1
  have c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.1
  have c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.2.1
  have c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.2.2
  have c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 7)).1
  have c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.1
  have c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.1
  have c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.1
  have c395 : (z 236 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.1
  have c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.2.1
  have c398 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 292 = true) := (ruleClauses _ _ _ _ _ (step5 7)).2.2.2.2.2.2.2
  have c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 8)).1
  have c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.1
  have c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.1
  have c416 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.2
  have c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 8)).1
  have c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.1
  have c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.1
  have c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.1
  have c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.1
  have c422 : (z 180 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.1
  have c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.2.1
  have c424 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 122 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.2.2
  have c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 8)).1
  have c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.1
  have c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.1
  have c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.1
  have c429 : (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.1
  have c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.1
  have c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.1
  have c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.2
  have c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 8)).1
  have c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.1
  have c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.1
  have c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.1
  have c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.1
  have c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.1
  have c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.2.1
  have c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.2.2
  have c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 8)).1
  have c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.1
  have c443 : (z 345 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.1
  have c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.1
  have c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.1
  have c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.1
  have c447 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.2.1
  have c448 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 293 = true) := (ruleClauses _ _ _ _ _ (step5 8)).2.2.2.2.2.2.2
  have c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 9)).1
  have c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.1
  have c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.1
  have c466 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.2
  have c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 9)).1
  have c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.1
  have c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.1
  have c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.1
  have c471 : (z 67 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.1
  have c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.1
  have c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.1
  have c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.2
  have c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 9)).1
  have c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.1
  have c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.1
  have c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.1
  have c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.1
  have c480 : (z 238 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.1
  have c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.2.1
  have c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.2.2
  have c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 9)).1
  have c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.1
  have c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.1
  have c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.1
  have c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.1
  have c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.1
  have c489 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.2.1
  have c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.2.2
  have c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 9)).1
  have c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.1
  have c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.1
  have c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.1
  have c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.1
  have c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.2.1
  have c498 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 294 = true) := (ruleClauses _ _ _ _ _ (step5 9)).2.2.2.2.2.2.2
  have c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 10)).1
  have c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.1
  have c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.1
  have c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.2
  have c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 10)).1
  have c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.1
  have c519 : (z 182 = true) ∨ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.1
  have c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.1
  have c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.1
  have c522 : (z 182 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.1
  have c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.1
  have c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.2
  have c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 10)).1
  have c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.1
  have c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.1
  have c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.1
  have c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.1
  have c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.1
  have c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.2.1
  have c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.2.2
  have c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 10)).1
  have c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.1
  have c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.1
  have c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.1
  have c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.1
  have c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.1
  have c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.2.1
  have c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.2.2.2
  have c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 10)).1
  have c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.1
  have c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.1
  have c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.1
  have c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.1
  have c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.2.1
  have c548 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 295 = true) := (ruleClauses _ _ _ _ _ (step5 10)).2.2.2.2.2.2.2
  have c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 11)).1
  have c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.1
  have c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.1
  have c566 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.2
  have c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 11)).1
  have c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.1
  have c569 : (z 183 = true) ∨ (z 125 = true) ∨ (z 127 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.1
  have c570 : (z 69 = true) ∨ (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.1
  have c571 : (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.1
  have c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.1
  have c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.2.1
  have c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.2.2
  have c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 11)).1
  have c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.1
  have c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.1
  have c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.1
  have c579 : (z 126 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.1
  have c580 : (z 240 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.1
  have c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.2.1
  have c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.2.2
  have c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 11)).1
  have c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.1
  have c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.1
  have c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.1
  have c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.1
  have c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.1
  have c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.2.1
  have c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true) := (ruleClauses _ _ _ _ _ (step4 11)).2.2.2.2.2.2.2
  have c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 11)).1
  have c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.1
  have c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.1
  have c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.1
  have c595 : (z 240 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.1
  have c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.1
  have c597 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.2.1
  have c598 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 296 = true) := (ruleClauses _ _ _ _ _ (step5 11)).2.2.2.2.2.2.2
  have c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 12)).1
  have c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.1
  have c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.2.2.2.2.2.1
  have c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.2.2.2.2.2.2
  have c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 12)).1
  have c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.1
  have c619 : (z 184 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.1
  have c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.1
  have c621 : (z 70 = true) ∨ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.1
  have c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.1
  have c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.1
  have c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.2
  have c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 12)).1
  have c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.1
  have c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.1
  have c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.1
  have c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.1
  have c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.1
  have c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.2.1
  have c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.2.2
  have c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 12)).1
  have c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.1
  have c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.1
  have c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.1
  have c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.1
  have c638 : (z 298 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.1
  have c639 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.2.1
  have c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true) := (ruleClauses _ _ _ _ _ (step4 12)).2.2.2.2.2.2.2
  have c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 12)).1
  have c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.1
  have c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.1
  have c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.1
  have c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.1
  have c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.1
  have c647 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.2.1
  have c648 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 297 = true) := (ruleClauses _ _ _ _ _ (step5 12)).2.2.2.2.2.2.2
  have c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 13)).1
  have c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.1
  have c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.2.2.2.2.2.1
  have c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.2.2.2.2.2.2
  have c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 13)).1
  have c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.1
  have c669 : (z 185 = true) ∨ (z 127 = true) ∨ (z 129 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.1
  have c670 : (z 71 = true) ∨ (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.1
  have c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.1
  have c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.1
  have c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.1
  have c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.2
  have c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 13)).1
  have c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.1
  have c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.1
  have c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.1
  have c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.1
  have c680 : (z 242 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.1
  have c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.2.1
  have c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.2.2
  have c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 13)).1
  have c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.1
  have c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.1
  have c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.1
  have c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.1
  have c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.1
  have c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.2.1
  have c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true) := (ruleClauses _ _ _ _ _ (step4 13)).2.2.2.2.2.2.2
  have c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 13)).1
  have c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.1
  have c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.1
  have c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.1
  have c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.1
  have c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.2.1
  have c698 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 298 = true) := (ruleClauses _ _ _ _ _ (step5 13)).2.2.2.2.2.2.2
  have c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 14)).1
  have c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.1
  have c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.1
  have c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.2
  have c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 14)).1
  have c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.1
  have c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.1
  have c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.1
  have c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.1
  have c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.2.1
  have c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.2.2
  have c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 14)).1
  have c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.1
  have c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.1
  have c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.1
  have c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.1
  have c730 : (z 243 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.1
  have c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.2.1
  have c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.2.2
  have c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 14)).1
  have c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.1
  have c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.1
  have c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.1
  have c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.1
  have c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.1
  have c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.2.1
  have c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.2.2.2.2.2
  have c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 14)).1
  have c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.1
  have c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.1
  have c744 : (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.1
  have c745 : (z 243 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.1
  have c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.1
  have c747 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.2.1
  have c748 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 299 = true) := (ruleClauses _ _ _ _ _ (step5 14)).2.2.2.2.2.2.2
  have c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 15)).1
  have c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.1
  have c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.1
  have c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.2
  have c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 15)).1
  have c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.1
  have c769 : (z 187 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.1
  have c770 : (z 73 = true) ∨ (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.1
  have c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.1
  have c772 : (z 187 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.1
  have c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.1
  have c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.2
  have c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 15)).1
  have c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.1
  have c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.1
  have c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.1
  have c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.1
  have c780 : (z 244 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.1
  have c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.2.1
  have c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.2.2
  have c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 15)).1
  have c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.1
  have c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.1
  have c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.1
  have c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.1
  have c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.2.1
  have c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.2.2.1
  have c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.2.2.2.2.2
  have c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 15)).1
  have c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.1
  have c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.1
  have c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.1
  have c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.1
  have c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.2.1
  have c798 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 300 = true) := (ruleClauses _ _ _ _ _ (step5 15)).2.2.2.2.2.2.2
  have c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 16)).1
  have c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.1
  have c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.1
  have c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.2
  have c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 16)).1
  have c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.1
  have c819 : (z 188 = true) ∨ (z 130 = true) ∨ (z 132 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.1
  have c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.1
  have c821 : (z 74 = true) ∨ (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.1
  have c822 : (z 188 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.1
  have c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.1
  have c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.2
  have c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 16)).1
  have c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.1
  have c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.1
  have c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.1
  have c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.1
  have c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.1
  have c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.2.1
  have c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.2.2
  have c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 16)).1
  have c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.1
  have c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.1
  have c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.1
  have c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.1
  have c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.1
  have c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.2.1
  have c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true) := (ruleClauses _ _ _ _ _ (step4 16)).2.2.2.2.2.2.2
  have c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 16)).1
  have c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.1
  have c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.1
  have c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.1
  have c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.1
  have c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.2.1
  have c848 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 301 = true) := (ruleClauses _ _ _ _ _ (step5 16)).2.2.2.2.2.2.2
  have c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 17)).1
  have c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.1
  have c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.1
  have c866 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.2
  have c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 17)).1
  have c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.1
  have c869 : (z 189 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.1
  have c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.1
  have c872 : (z 189 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.1
  have c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.2.1
  have c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.2.2
  have c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 17)).1
  have c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.1
  have c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.1
  have c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.1
  have c879 : (z 132 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.1
  have c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.1
  have c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.2.1
  have c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.2.2
  have c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 17)).1
  have c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.1
  have c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.1
  have c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.1
  have c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.1
  have c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.1
  have c889 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.2.1
  have c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.2.2
  have c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 17)).1
  have c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.1
  have c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.1
  have c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.1
  have c895 : (z 246 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.1
  have c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.2.1
  have c897 : (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.2.2.1
  have c898 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 302 = true) := (ruleClauses _ _ _ _ _ (step5 17)).2.2.2.2.2.2.2
  have c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 18)).1
  have c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 18)).2.1
  have c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step1 18)).2.2.2.2.2.2.1
  have c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step1 18)).2.2.2.2.2.2.2
  have c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 18)).1
  have c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.1
  have c919 : (z 190 = true) ∨ (z 132 = true) ∨ (z 134 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.1
  have c920 : (z 76 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.1
  have c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.1
  have c922 : (z 190 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.1
  have c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.2.1
  have c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true) := (ruleClauses _ _ _ _ _ (step2 18)).2.2.2.2.2.2.2
  have c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 18)).1
  have c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.1
  have c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.1
  have c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.1
  have c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.1
  have c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.1
  have c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.2.1
  have c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true) := (ruleClauses _ _ _ _ _ (step3 18)).2.2.2.2.2.2.2
  have c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 18)).1
  have c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.1
  have c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.1
  have c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.1
  have c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.1
  have c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.1
  have c939 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.2.1
  have c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true) := (ruleClauses _ _ _ _ _ (step4 18)).2.2.2.2.2.2.2
  have c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 18)).1
  have c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.1
  have c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.1
  have c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.1
  have c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.1
  have c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.2.1
  have c948 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 303 = true) := (ruleClauses _ _ _ _ _ (step5 18)).2.2.2.2.2.2.2
  have c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 19)).1
  have c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.1
  have c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.2.2.2.2.2.1
  have c966 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step1 19)).2.2.2.2.2.2.2
  have c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 19)).1
  have c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.1
  have c970 : (z 77 = true) ∨ (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.1
  have c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.1
  have c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.2.1
  have c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.2.2.1
  have c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true) := (ruleClauses _ _ _ _ _ (step2 19)).2.2.2.2.2.2.2
  have c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 19)).1
  have c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.1
  have c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.1
  have c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.1
  have c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.1
  have c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.1
  have c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.2.1
  have c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true) := (ruleClauses _ _ _ _ _ (step3 19)).2.2.2.2.2.2.2
  have c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 19)).1
  have c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.1
  have c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.1
  have c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.1
  have c987 : (z 191 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.1
  have c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.1
  have c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.2.1
  have c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true) := (ruleClauses _ _ _ _ _ (step4 19)).2.2.2.2.2.2.2
  have c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 19)).1
  have c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.1
  have c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.1
  have c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.1
  have c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.1
  have c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.2.1
  have c998 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 304 = true) := (ruleClauses _ _ _ _ _ (step5 19)).2.2.2.2.2.2.2
  have c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 20)).1
  have c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 20)).2.1
  have c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 20)).2.2.2.2.2.2.1
  have c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 20)).1
  have c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.1
  have c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.1
  have c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.1
  have c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.2.1
  have c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true) := (ruleClauses _ _ _ _ _ (step2 20)).2.2.2.2.2.2.2
  have c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 20)).1
  have c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.1
  have c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.1
  have c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.1
  have c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.1
  have c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.1
  have c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.2.1
  have c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true) := (ruleClauses _ _ _ _ _ (step3 20)).2.2.2.2.2.2.2
  have c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 20)).1
  have c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.1
  have c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.1
  have c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.1
  have c1037 : (z 192 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.1
  have c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.1
  have c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.2.1
  have c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true) := (ruleClauses _ _ _ _ _ (step4 20)).2.2.2.2.2.2.2
  have c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 20)).1
  have c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.1
  have c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.1
  have c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.1
  have c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.1
  have c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.2.1
  have c1048 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 305 = true) := (ruleClauses _ _ _ _ _ (step5 20)).2.2.2.2.2.2.2
  have c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 21)).1
  have c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 21)).2.1
  have c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step1 21)).2.2.2.2.2.2.1
  have c1066 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step1 21)).2.2.2.2.2.2.2
  have c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 21)).1
  have c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.1
  have c1069 : (z 193 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.1
  have c1070 : (z 79 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.1
  have c1071 : (z 79 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.1
  have c1072 : (z 193 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.1
  have c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.2.1
  have c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true) := (ruleClauses _ _ _ _ _ (step2 21)).2.2.2.2.2.2.2
  have c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 21)).1
  have c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.1
  have c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.1
  have c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.1
  have c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.1
  have c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.1
  have c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.2.1
  have c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true) := (ruleClauses _ _ _ _ _ (step3 21)).2.2.2.2.2.2.2
  have c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 21)).1
  have c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.1
  have c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.1
  have c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.1
  have c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.1
  have c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.1
  have c1089 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.2.1
  have c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true) := (ruleClauses _ _ _ _ _ (step4 21)).2.2.2.2.2.2.2
  have c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 21)).1
  have c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.1
  have c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.1
  have c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.1
  have c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.2.1
  have c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 21)).2.2.2.2.2.1
  have c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 22)).1
  have c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 22)).2.1
  have c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 22)).2.2.2.2.2.2.1
  have c1116 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 79 = true) := (ruleClauses _ _ _ _ _ (step1 22)).2.2.2.2.2.2.2
  have c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 22)).1
  have c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.1
  have c1119 : (z 194 = true) ∨ (z 136 = true) ∨ (z 138 = true) ∨ ¬ (z 80 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.1
  have c1120 : (z 80 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.1
  have c1121 : (z 80 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.1
  have c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.1
  have c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.2.1
  have c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true) := (ruleClauses _ _ _ _ _ (step2 22)).2.2.2.2.2.2.2
  have c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 22)).1
  have c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.1
  have c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.1
  have c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.1
  have c1129 : (z 137 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.1
  have c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.1
  have c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.2.1
  have c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true) := (ruleClauses _ _ _ _ _ (step3 22)).2.2.2.2.2.2.2
  have c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 22)).1
  have c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.1
  have c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.1
  have c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.1
  have c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.1
  have c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.1
  have c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.2.1
  have c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true) := (ruleClauses _ _ _ _ _ (step4 22)).2.2.2.2.2.2.2
  have c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 22)).1
  have c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.1
  have c1143 : (z 344 = true) ∨ (z 307 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.1
  have c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.1
  have c1145 : (z 251 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.2.1
  have c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.2.2.1
  have c1148 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 307 = true) := (ruleClauses _ _ _ _ _ (step5 22)).2.2.2.2.2.2.2
  have c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 23)).1
  have c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 23)).2.1
  have c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step1 23)).2.2.2.2.2.2.1
  have c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 23)).1
  have c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.1
  have c1169 : (z 195 = true) ∨ (z 137 = true) ∨ (z 139 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.1
  have c1171 : (z 81 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.1
  have c1172 : (z 195 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.2.1
  have c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.2.2.1
  have c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true) := (ruleClauses _ _ _ _ _ (step2 23)).2.2.2.2.2.2.2
  have c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 23)).1
  have c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.1
  have c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.1
  have c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.1
  have c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.1
  have c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.1
  have c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.2.1
  have c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true) := (ruleClauses _ _ _ _ _ (step3 23)).2.2.2.2.2.2.2
  have c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 23)).1
  have c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.1
  have c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.1
  have c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.1
  have c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.1
  have c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.1
  have c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.2.1
  have c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true) := (ruleClauses _ _ _ _ _ (step4 23)).2.2.2.2.2.2.2
  have c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 23)).1
  have c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.1
  have c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.1
  have c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.1
  have c1195 : (z 252 = true) ∨ (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.1
  have c1196 : (z 345 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.2.1
  have c1197 : (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.2.2.1
  have c1198 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 308 = true) := (ruleClauses _ _ _ _ _ (step5 23)).2.2.2.2.2.2.2
  have c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 24)).1
  have c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 24)).2.1
  have c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step1 24)).2.2.2.2.2.2.1
  have c1216 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 81 = true) := (ruleClauses _ _ _ _ _ (step1 24)).2.2.2.2.2.2.2
  have c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 24)).1
  have c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.1
  have c1219 : (z 196 = true) ∨ (z 138 = true) ∨ (z 140 = true) ∨ ¬ (z 82 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.1
  have c1220 : (z 82 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.1
  have c1221 : (z 82 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.1
  have c1222 : (z 196 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.2.1
  have c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.2.2.1
  have c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true) := (ruleClauses _ _ _ _ _ (step2 24)).2.2.2.2.2.2.2
  have c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 24)).1
  have c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.1
  have c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.1
  have c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.1
  have c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.1
  have c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.1
  have c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.2.1
  have c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true) := (ruleClauses _ _ _ _ _ (step3 24)).2.2.2.2.2.2.2
  have c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 24)).1
  have c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.1
  have c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.1
  have c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.1
  have c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.1
  have c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.1
  have c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.2.1
  have c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true) := (ruleClauses _ _ _ _ _ (step4 24)).2.2.2.2.2.2.2
  have c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 24)).1
  have c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.1
  have c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.1
  have c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.1
  have c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.1
  have c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.2.1
  have c1248 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 309 = true) := (ruleClauses _ _ _ _ _ (step5 24)).2.2.2.2.2.2.2
  have c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 25)).1
  have c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 25)).2.1
  have c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 25)).2.2.2.2.2.2.1
  have c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 25)).1
  have c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.1
  have c1269 : (z 197 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 83 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.1
  have c1270 : (z 83 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.1
  have c1271 : (z 83 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.1
  have c1272 : (z 197 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.1
  have c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.2.1
  have c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true) := (ruleClauses _ _ _ _ _ (step2 25)).2.2.2.2.2.2.2
  have c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 25)).1
  have c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.1
  have c1277 : (z 254 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.1
  have c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.1
  have c1279 : (z 140 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.1
  have c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.1
  have c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.2.1
  have c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true) := (ruleClauses _ _ _ _ _ (step3 25)).2.2.2.2.2.2.2
  have c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 25)).1
  have c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.1
  have c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.1
  have c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.1
  have c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.1
  have c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.1
  have c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.2.1
  have c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) := (ruleClauses _ _ _ _ _ (step4 25)).2.2.2.2.2.2.2
  have c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 25)).1
  have c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.1
  have c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.1
  have c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.1
  have c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.1
  have c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.2.1
  have c1297 : (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.2.2.1
  have c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true) := (ruleClauses _ _ _ _ _ (step5 25)).2.2.2.2.2.2.2
  have c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 26)).1
  have c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 26)).2.1
  have c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step1 26)).2.2.2.2.2.2.1
  have c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 26)).1
  have c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.1
  have c1319 : (z 198 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.1
  have c1321 : (z 84 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.1
  have c1322 : (z 198 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.2.1
  have c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.2.2.1
  have c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true) := (ruleClauses _ _ _ _ _ (step2 26)).2.2.2.2.2.2.2
  have c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 26)).1
  have c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.1
  have c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.1
  have c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.1
  have c1329 : (z 141 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.1
  have c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.1
  have c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.2.1
  have c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true) := (ruleClauses _ _ _ _ _ (step3 26)).2.2.2.2.2.2.2
  have c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 26)).1
  have c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.1
  have c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.1
  have c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.1
  have c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.1
  have c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.1
  have c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.2.1
  have c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true) := (ruleClauses _ _ _ _ _ (step4 26)).2.2.2.2.2.2.2
  have c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 26)).1
  have c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.1
  have c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.1
  have c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.1
  have c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.1
  have c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.2.1
  have c1347 : (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.2.2.1
  have c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true) := (ruleClauses _ _ _ _ _ (step5 26)).2.2.2.2.2.2.2
  have c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 27)).1
  have c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.1
  have c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.2.2.2.2.2.1
  have c1366 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 84 = true) := (ruleClauses _ _ _ _ _ (step1 27)).2.2.2.2.2.2.2
  have c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 27)).1
  have c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.1
  have c1369 : (z 199 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 85 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.1
  have c1371 : (z 85 = true) ∨ (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.1
  have c1372 : (z 199 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.1
  have c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.2.1
  have c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true) := (ruleClauses _ _ _ _ _ (step2 27)).2.2.2.2.2.2.2
  have c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 27)).1
  have c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.1
  have c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.1
  have c1378 : (z 142 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.1
  have c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.1
  have c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.1
  have c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.2.1
  have c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true) := (ruleClauses _ _ _ _ _ (step3 27)).2.2.2.2.2.2.2
  have c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 27)).1
  have c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.1
  have c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.1
  have c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.1
  have c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.1
  have c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.1
  have c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.2.1
  have c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true) := (ruleClauses _ _ _ _ _ (step4 27)).2.2.2.2.2.2.2
  have c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 27)).1
  have c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.1
  have c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.1
  have c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.1
  have c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.1
  have c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.2.1
  have c1398 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 312 = true) := (ruleClauses _ _ _ _ _ (step5 27)).2.2.2.2.2.2.2
  have c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 28)).1
  have c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 28)).2.1
  have c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 28)).2.2.2.2.2.2.1
  have c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 28)).1
  have c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.1
  have c1419 : (z 200 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 86 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.1
  have c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.1
  have c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.2.2.1
  have c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true) := (ruleClauses _ _ _ _ _ (step2 28)).2.2.2.2.2.2.2
  have c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 28)).1
  have c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.1
  have c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.1
  have c1428 : (z 143 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.1
  have c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.1
  have c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.1
  have c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.2.1
  have c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true) := (ruleClauses _ _ _ _ _ (step3 28)).2.2.2.2.2.2.2
  have c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 28)).1
  have c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.1
  have c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.1
  have c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.1
  have c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.1
  have c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.1
  have c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.2.1
  have c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true) := (ruleClauses _ _ _ _ _ (step4 28)).2.2.2.2.2.2.2
  have c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 28)).1
  have c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.1
  have c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.1
  have c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.1
  have c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.2.1
  have c1447 : (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.2.2.1
  have c1448 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 313 = true) := (ruleClauses _ _ _ _ _ (step5 28)).2.2.2.2.2.2.2
  have c1459 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 29)).1
  have c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 29)).2.1
  have c1465 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step1 29)).2.2.2.2.2.2.1
  have c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 29)).1
  have c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.1
  have c1469 : (z 201 = true) ∨ (z 143 = true) ∨ (z 145 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.1
  have c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.1
  have c1472 : (z 201 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.1
  have c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.2.1
  have c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true) := (ruleClauses _ _ _ _ _ (step2 29)).2.2.2.2.2.2.2
  have c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 29)).1
  have c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.1
  have c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.1
  have c1478 : (z 144 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.1
  have c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.1
  have c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.1
  have c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.2.1
  have c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true) := (ruleClauses _ _ _ _ _ (step3 29)).2.2.2.2.2.2.2
  have c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 29)).1
  have c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.1
  have c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.1
  have c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.1
  have c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.1
  have c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.1
  have c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.2.1
  have c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true) := (ruleClauses _ _ _ _ _ (step4 29)).2.2.2.2.2.2.2
  have c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 29)).1
  have c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.1
  have c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.1
  have c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.1
  have c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.1
  have c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.1
  have c1497 : (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.2.1
  have c1498 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 314 = true) := (ruleClauses _ _ _ _ _ (step5 29)).2.2.2.2.2.2.2
  have c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 30)).1
  have c1510 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.1
  have c1515 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.2.2.2.2.2.1
  have c1516 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 87 = true) := (ruleClauses _ _ _ _ _ (step1 30)).2.2.2.2.2.2.2
  have c1517 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 30)).1
  have c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.1
  have c1519 : (z 202 = true) ∨ (z 144 = true) ∨ (z 146 = true) ∨ ¬ (z 88 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.1
  have c1520 : (z 88 = true) ∨ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.1
  have c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.1
  have c1522 : (z 202 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.1
  have c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.2.1
  have c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true) := (ruleClauses _ _ _ _ _ (step2 30)).2.2.2.2.2.2.2
  have c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 30)).1
  have c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.1
  have c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.1
  have c1528 : (z 145 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.1
  have c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.1
  have c1530 : (z 259 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.1
  have c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.2.1
  have c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true) := (ruleClauses _ _ _ _ _ (step3 30)).2.2.2.2.2.2.2
  have c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 30)).1
  have c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.1
  have c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.1
  have c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.1
  have c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.1
  have c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.1
  have c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.2.1
  have c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true) := (ruleClauses _ _ _ _ _ (step4 30)).2.2.2.2.2.2.2
  have c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 30)).1
  have c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.1
  have c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.1
  have c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.1
  have c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.1
  have c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.2.1
  have c1548 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 315 = true) := (ruleClauses _ _ _ _ _ (step5 30)).2.2.2.2.2.2.2
  have c1559 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 31)).1
  have c1560 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 31)).2.1
  have c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 31)).2.2.2.2.2.2.1
  have c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 31)).1
  have c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.1
  have c1570 : (z 89 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.1
  have c1571 : (z 89 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.1
  have c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.2.2.1
  have c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true) := (ruleClauses _ _ _ _ _ (step2 31)).2.2.2.2.2.2.2
  have c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 31)).1
  have c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.1
  have c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.1
  have c1578 : (z 146 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.1
  have c1579 : (z 146 = true) ∨ (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.1
  have c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.1
  have c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.2.1
  have c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true) := (ruleClauses _ _ _ _ _ (step3 31)).2.2.2.2.2.2.2
  have c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 31)).1
  have c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.1
  have c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.1
  have c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.1
  have c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.1
  have c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.1
  have c1589 : (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.2.1
  have c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true) := (ruleClauses _ _ _ _ _ (step4 31)).2.2.2.2.2.2.2
  have c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 31)).1
  have c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.1
  have c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.1
  have c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.1
  have c1595 : (z 260 = true) ∨ (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.1
  have c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.2.1
  have c1598 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 316 = true) := (ruleClauses _ _ _ _ _ (step5 31)).2.2.2.2.2.2.2
  have c1609 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 32)).1
  have c1610 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.1
  have c1615 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.2.2.2.2.2.1
  have c1616 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 89 = true) := (ruleClauses _ _ _ _ _ (step1 32)).2.2.2.2.2.2.2
  have c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 32)).1
  have c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.1
  have c1621 : (z 90 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.1
  have c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.2.2.1
  have c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true) := (ruleClauses _ _ _ _ _ (step2 32)).2.2.2.2.2.2.2
  have c1625 : (z 204 = true) ∨ (z 203 = true) ∨ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 32)).1
  have c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.1
  have c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.1
  have c1628 : (z 147 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.1
  have c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.1
  have c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.1
  have c1631 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.2.1
  have c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true) := (ruleClauses _ _ _ _ _ (step3 32)).2.2.2.2.2.2.2
  have c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 32)).1
  have c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.1
  have c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.1
  have c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.1
  have c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.1
  have c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.1
  have c1639 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.2.1
  have c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true) := (ruleClauses _ _ _ _ _ (step4 32)).2.2.2.2.2.2.2
  have c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 32)).1
  have c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.1
  have c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.1
  have c1644 : (z 261 = true) ∨ (z 317 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.1
  have c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.1
  have c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.2.1
  have c1648 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 317 = true) := (ruleClauses _ _ _ _ _ (step5 32)).2.2.2.2.2.2.2
  have c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 33)).1
  have c1660 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.1
  have c1665 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.2.2.2.2.2.1
  have c1666 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 90 = true) := (ruleClauses _ _ _ _ _ (step1 33)).2.2.2.2.2.2.2
  have c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 33)).1
  have c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.1
  have c1669 : (z 205 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 91 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.1
  have c1670 : (z 91 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.1
  have c1671 : (z 91 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.1
  have c1672 : (z 205 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.1
  have c1673 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.2.1
  have c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true) := (ruleClauses _ _ _ _ _ (step2 33)).2.2.2.2.2.2.2
  have c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 33)).1
  have c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.1
  have c1677 : (z 262 = true) ∨ (z 204 = true) ∨ (z 206 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.1
  have c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.1
  have c1680 : (z 262 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.1
  have c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.2.1
  have c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true) := (ruleClauses _ _ _ _ _ (step3 33)).2.2.2.2.2.2.2
  have c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 33)).1
  have c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.1
  have c1685 : (z 319 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.1
  have c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.1
  have c1687 : (z 205 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.1
  have c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.1
  have c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.2.1
  have c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true) := (ruleClauses _ _ _ _ _ (step4 33)).2.2.2.2.2.2.2
  have c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 33)).1
  have c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.1
  have c1693 : (z 343 = true) ∨ (z 318 = true) ∨ (z 320 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.1
  have c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.1
  have c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.1
  have c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.2.1
  have c1698 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 318 = true) := (ruleClauses _ _ _ _ _ (step5 33)).2.2.2.2.2.2.2
  have c1709 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 34)).1
  have c1710 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 34)).2.1
  have c1715 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 34)).2.2.2.2.2.2.1
  have c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 34)).1
  have c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.1
  have c1720 : (z 92 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.1
  have c1721 : (z 92 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.1
  have c1722 : (z 206 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.1
  have c1723 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.2.1
  have c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true) := (ruleClauses _ _ _ _ _ (step2 34)).2.2.2.2.2.2.2
  have c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 34)).1
  have c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.1
  have c1727 : (z 263 = true) ∨ (z 205 = true) ∨ (z 207 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.1
  have c1728 : (z 149 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.1
  have c1729 : (z 149 = true) ∨ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.1
  have c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.1
  have c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.2.1
  have c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true) := (ruleClauses _ _ _ _ _ (step3 34)).2.2.2.2.2.2.2
  have c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 34)).1
  have c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.1
  have c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.1
  have c1736 : (z 206 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.1
  have c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.1
  have c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.1
  have c1739 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.2.1
  have c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true) := (ruleClauses _ _ _ _ _ (step4 34)).2.2.2.2.2.2.2
  have c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 34)).1
  have c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.1
  have c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.1
  have c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.1
  have c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.1
  have c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.2.1
  have c1747 : (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.2.2.1
  have c1748 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 319 = true) := (ruleClauses _ _ _ _ _ (step5 34)).2.2.2.2.2.2.2
  have c1759 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 35)).1
  have c1760 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 35)).2.1
  have c1766 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 92 = true) := (ruleClauses _ _ _ _ _ (step1 35)).2.2.2.2.2.2.2
  have c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 35)).1
  have c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.1
  have c1769 : (z 207 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.1
  have c1771 : (z 93 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.1
  have c1772 : (z 207 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.1
  have c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.2.1
  have c1774 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 149 = true) := (ruleClauses _ _ _ _ _ (step2 35)).2.2.2.2.2.2.2
  have c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 35)).1
  have c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.1
  have c1777 : (z 264 = true) ∨ (z 206 = true) ∨ (z 208 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.1
  have c1778 : (z 150 = true) ∨ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.1
  have c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.1
  have c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.1
  have c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.2.1
  have c1782 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 206 = true) := (ruleClauses _ _ _ _ _ (step3 35)).2.2.2.2.2.2.2
  have c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 35)).1
  have c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.1
  have c1785 : (z 321 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.1
  have c1786 : (z 207 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.1
  have c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.1
  have c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.1
  have c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.2.1
  have c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true) := (ruleClauses _ _ _ _ _ (step4 35)).2.2.2.2.2.2.2
  have c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 35)).1
  have c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.1
  have c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.1
  have c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.1
  have c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.1
  have c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.2.1
  have c1797 : (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.2.2.1
  have c1798 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 320 = true) := (ruleClauses _ _ _ _ _ (step5 35)).2.2.2.2.2.2.2
  have c1809 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 36)).1
  have c1810 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.1
  have c1815 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.2.2.2.2.2.1
  have c1816 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 93 = true) := (ruleClauses _ _ _ _ _ (step1 36)).2.2.2.2.2.2.2
  have c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 36)).1
  have c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.1
  have c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.1
  have c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.2.1
  have c1824 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 150 = true) := (ruleClauses _ _ _ _ _ (step2 36)).2.2.2.2.2.2.2
  have c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 36)).1
  have c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.1
  have c1827 : (z 265 = true) ∨ (z 207 = true) ∨ (z 209 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.1
  have c1828 : (z 151 = true) ∨ (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.1
  have c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.1
  have c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.1
  have c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.2.1
  have c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true) := (ruleClauses _ _ _ _ _ (step3 36)).2.2.2.2.2.2.2
  have c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 36)).1
  have c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.1
  have c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.1
  have c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.1
  have c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.1
  have c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.1
  have c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.2.1
  have c1840 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 264 = true) := (ruleClauses _ _ _ _ _ (step4 36)).2.2.2.2.2.2.2
  have c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 36)).1
  have c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.1
  have c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.1
  have c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.1
  have c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.1
  have c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.2.1
  have c1847 : (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 36)).2.2.2.2.2.2.1
  have c1859 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 37)).1
  have c1860 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.1
  have c1865 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.2.2.2.2.2.1
  have c1866 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 94 = true) := (ruleClauses _ _ _ _ _ (step1 37)).2.2.2.2.2.2.2
  have c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 37)).1
  have c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.1
  have c1869 : (z 209 = true) ∨ (z 151 = true) ∨ (z 153 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.1
  have c1870 : (z 95 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.1
  have c1871 : (z 95 = true) ∨ (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.1
  have c1872 : (z 209 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.1
  have c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.2.1
  have c1874 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 151 = true) := (ruleClauses _ _ _ _ _ (step2 37)).2.2.2.2.2.2.2
  have c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 37)).1
  have c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.1
  have c1877 : (z 266 = true) ∨ (z 208 = true) ∨ (z 210 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.1
  have c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.1
  have c1879 : (z 152 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.1
  have c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.1
  have c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.2.1
  have c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true) := (ruleClauses _ _ _ _ _ (step3 37)).2.2.2.2.2.2.2
  have c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 37)).1
  have c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.1
  have c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.1
  have c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.1
  have c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.1
  have c1888 : (z 323 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.1
  have c1889 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.2.1
  have c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true) := (ruleClauses _ _ _ _ _ (step4 37)).2.2.2.2.2.2.2
  have c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 37)).1
  have c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.1
  have c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.1
  have c1894 : (z 266 = true) ∨ (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.1
  have c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.1
  have c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.2.1
  have c1897 : (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.2.2.1
  have c1898 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 322 = true) := (ruleClauses _ _ _ _ _ (step5 37)).2.2.2.2.2.2.2
  have c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 38)).1
  have c1910 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 38)).2.1
  have c1916 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 95 = true) := (ruleClauses _ _ _ _ _ (step1 38)).2.2.2.2.2.2.2
  have c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 38)).1
  have c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.1
  have c1919 : (z 210 = true) ∨ (z 152 = true) ∨ (z 154 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.1
  have c1920 : (z 96 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.1
  have c1921 : (z 96 = true) ∨ (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.1
  have c1922 : (z 210 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.1
  have c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.2.1
  have c1924 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 152 = true) := (ruleClauses _ _ _ _ _ (step2 38)).2.2.2.2.2.2.2
  have c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 38)).1
  have c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.1
  have c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.1
  have c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.1
  have c1929 : (z 153 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.1
  have c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.1
  have c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.2.1
  have c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true) := (ruleClauses _ _ _ _ _ (step3 38)).2.2.2.2.2.2.2
  have c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 38)).1
  have c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.1
  have c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.1
  have c1936 : (z 210 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.1
  have c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.1
  have c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.1
  have c1939 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.2.1
  have c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true) := (ruleClauses _ _ _ _ _ (step4 38)).2.2.2.2.2.2.2
  have c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 38)).1
  have c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.1
  have c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.1
  have c1944 : (z 267 = true) ∨ (z 323 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.1
  have c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.1
  have c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.2.1
  have c1948 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 323 = true) := (ruleClauses _ _ _ _ _ (step5 38)).2.2.2.2.2.2.2
  have c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 39)).1
  have c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.1
  have c1965 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.2.2.2.2.2.1
  have c1966 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 96 = true) := (ruleClauses _ _ _ _ _ (step1 39)).2.2.2.2.2.2.2
  have c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 39)).1
  have c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.1
  have c1969 : (z 211 = true) ∨ (z 153 = true) ∨ (z 155 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.1
  have c1970 : (z 97 = true) ∨ (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.1
  have c1971 : (z 97 = true) ∨ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.1
  have c1972 : (z 211 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.1
  have c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.2.1
  have c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true) := (ruleClauses _ _ _ _ _ (step2 39)).2.2.2.2.2.2.2
  have c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 39)).1
  have c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.1
  have c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.1
  have c1978 : (z 154 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.1
  have c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.1
  have c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.1
  have c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.2.1
  have c1982 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 210 = true) := (ruleClauses _ _ _ _ _ (step3 39)).2.2.2.2.2.2.2
  have c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 39)).1
  have c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.1
  have c1985 : (z 325 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.1
  have c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.1
  have c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.1
  have c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.1
  have c1989 : (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.2.1
  have c1990 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 267 = true) := (ruleClauses _ _ _ _ _ (step4 39)).2.2.2.2.2.2.2
  have c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 39)).1
  have c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.1
  have c1993 : (z 343 = true) ∨ (z 324 = true) ∨ (z 326 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.1
  have c1994 : (z 268 = true) ∨ (z 324 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.1
  have c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.1
  have c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 39)).2.2.2.2.2.1
  have c2009 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 40)).1
  have c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 40)).2.1
  have c2016 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 97 = true) := (ruleClauses _ _ _ _ _ (step1 40)).2.2.2.2.2.2.2
  have c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 40)).1
  have c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.1
  have c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.1
  have c2021 : (z 98 = true) ∨ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.1
  have c2022 : (z 212 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.1
  have c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.2.1
  have c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true) := (ruleClauses _ _ _ _ _ (step2 40)).2.2.2.2.2.2.2
  have c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 40)).1
  have c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.1
  have c2027 : (z 269 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.1
  have c2028 : (z 155 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.1
  have c2029 : (z 155 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.1
  have c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.1
  have c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.2.1
  have c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true) := (ruleClauses _ _ _ _ _ (step3 40)).2.2.2.2.2.2.2
  have c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 40)).1
  have c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.1
  have c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.1
  have c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.1
  have c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.1
  have c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.1
  have c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.2.1
  have c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true) := (ruleClauses _ _ _ _ _ (step4 40)).2.2.2.2.2.2.2
  have c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 40)).1
  have c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.1
  have c2043 : (z 344 = true) ∨ (z 325 = true) ∨ (z 327 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.1
  have c2044 : (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.1
  have c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.1
  have c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.2.1
  have c2047 : (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.2.2.1
  have c2048 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 325 = true) := (ruleClauses _ _ _ _ _ (step5 40)).2.2.2.2.2.2.2
  have c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 41)).1
  have c2060 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 41)).2.1
  have c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true) := (ruleClauses _ _ _ _ _ (step1 41)).2.2.2.2.2.2.2
  have c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 41)).1
  have c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.1
  have c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.1
  have c2071 : (z 99 = true) ∨ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.1
  have c2072 : (z 213 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.1
  have c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.2.1
  have c2074 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 155 = true) := (ruleClauses _ _ _ _ _ (step2 41)).2.2.2.2.2.2.2
  have c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 41)).1
  have c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.1
  have c2077 : (z 270 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.1
  have c2078 : (z 156 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.1
  have c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.1
  have c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.1
  have c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.2.1
  have c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true) := (ruleClauses _ _ _ _ _ (step3 41)).2.2.2.2.2.2.2
  have c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 41)).1
  have c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.1
  have c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.1
  have c2086 : (z 213 = true) ∨ (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.1
  have c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.1
  have c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.1
  have c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.2.1
  have c2090 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 269 = true) := (ruleClauses _ _ _ _ _ (step4 41)).2.2.2.2.2.2.2
  have c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 41)).1
  have c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.1
  have c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.1
  have c2094 : (z 270 = true) ∨ (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.1
  have c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.1
  have c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.2.1
  have c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.2.2.1
  have c2098 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 326 = true) := (ruleClauses _ _ _ _ _ (step5 41)).2.2.2.2.2.2.2
  have c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 42)).1
  have c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 42)).2.1
  have c2116 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 99 = true) := (ruleClauses _ _ _ _ _ (step1 42)).2.2.2.2.2.2.2
  have c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 42)).1
  have c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.1
  have c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.1
  have c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.1
  have c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.2.1
  have c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true) := (ruleClauses _ _ _ _ _ (step2 42)).2.2.2.2.2.2.2
  have c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 42)).1
  have c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.1
  have c2127 : (z 271 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.1
  have c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.1
  have c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.1
  have c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.1
  have c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.2.1
  have c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true) := (ruleClauses _ _ _ _ _ (step3 42)).2.2.2.2.2.2.2
  have c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 42)).1
  have c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.1
  have c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.1
  have c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.1
  have c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.1
  have c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.1
  have c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.2.1
  have c2140 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 270 = true) := (ruleClauses _ _ _ _ _ (step4 42)).2.2.2.2.2.2.2
  have c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 42)).1
  have c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.1
  have c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.1
  have c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.1
  have c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.1
  have c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.2.1
  have c2147 : (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 42)).2.2.2.2.2.2.1
  have c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 43)).1
  have c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.1
  have c2165 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.2.2.2.2.2.1
  have c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true) := (ruleClauses _ _ _ _ _ (step1 43)).2.2.2.2.2.2.2
  have c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 43)).1
  have c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.1
  have c2169 : (z 215 = true) ∨ (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.1
  have c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.1
  have c2171 : (z 101 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.1
  have c2172 : (z 215 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.1
  have c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.2.1
  have c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true) := (ruleClauses _ _ _ _ _ (step2 43)).2.2.2.2.2.2.2
  have c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 43)).1
  have c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.1
  have c2177 : (z 272 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.1
  have c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.1
  have c2179 : (z 158 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.1
  have c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.1
  have c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.2.1
  have c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true) := (ruleClauses _ _ _ _ _ (step3 43)).2.2.2.2.2.2.2
  have c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 43)).1
  have c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.1
  have c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.1
  have c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.1
  have c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.1
  have c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.1
  have c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.2.1
  have c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true) := (ruleClauses _ _ _ _ _ (step4 43)).2.2.2.2.2.2.2
  have c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 43)).1
  have c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.1
  have c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.1
  have c2194 : (z 272 = true) ∨ (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.1
  have c2195 : (z 272 = true) ∨ (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 328 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.1
  have c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.2.1
  have c2197 : (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 43)).2.2.2.2.2.2.1
  have c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true) := (ruleClauses _ _ _ _ _ (step1 44)).1
  have c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.1
  have c2215 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.2.2.2.2.2.1
  have c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true) := (ruleClauses _ _ _ _ _ (step1 44)).2.2.2.2.2.2.2
  have c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 44)).1
  have c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.1
  have c2219 : (z 216 = true) ∨ (z 158 = true) ∨ (z 160 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.1
  have c2220 : (z 102 = true) ∨ (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.1
  have c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.2.2.1
  have c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true) := (ruleClauses _ _ _ _ _ (step2 44)).2.2.2.2.2.2.2
  have c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 44)).1
  have c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.1
  have c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.1
  have c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.1
  have c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.1
  have c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.1
  have c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.2.1
  have c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true) := (ruleClauses _ _ _ _ _ (step3 44)).2.2.2.2.2.2.2
  have c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 44)).1
  have c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.1
  have c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.1
  have c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.1
  have c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.1
  have c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.1
  have c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.2.1
  have c2240 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 272 = true) := (ruleClauses _ _ _ _ _ (step4 44)).2.2.2.2.2.2.2
  have c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 44)).1
  have c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.1
  have c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.1
  have c2244 : (z 273 = true) ∨ (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.1
  have c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.1
  have c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.2.1
  have c2247 : (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 44)).2.2.2.2.2.2.1
  have c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true) := (ruleClauses _ _ _ _ _ (step1 45)).1
  have c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step1 45)).2.1
  have c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true) := (ruleClauses _ _ _ _ _ (step1 45)).2.2.2.2.2.2.2
  have c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 45)).1
  have c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.1
  have c2269 : (z 217 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.1
  have c2270 : (z 103 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.1
  have c2272 : (z 217 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.1
  have c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.2.1
  have c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true) := (ruleClauses _ _ _ _ _ (step2 45)).2.2.2.2.2.2.2
  have c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 45)).1
  have c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.1
  have c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.1
  have c2278 : (z 160 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.1
  have c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.1
  have c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.1
  have c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.2.1
  have c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true) := (ruleClauses _ _ _ _ _ (step3 45)).2.2.2.2.2.2.2
  have c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 45)).1
  have c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.1
  have c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.1
  have c2286 : (z 217 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.1
  have c2287 : (z 217 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.1
  have c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.1
  have c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.2.1
  have c2290 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 273 = true) := (ruleClauses _ _ _ _ _ (step4 45)).2.2.2.2.2.2.2
  have c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 45)).1
  have c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.1
  have c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.1
  have c2294 : (z 274 = true) ∨ (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.1
  have c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.1
  have c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.2.1
  have c2297 : (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 45)).2.2.2.2.2.2.1
  have c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true) := (ruleClauses _ _ _ _ _ (step1 46)).1
  have c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.1
  have c2315 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.2.2.2.2.2.1
  have c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true) := (ruleClauses _ _ _ _ _ (step1 46)).2.2.2.2.2.2.2
  have c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 46)).1
  have c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.1
  have c2319 : (z 218 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.1
  have c2320 : (z 104 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.1
  have c2321 : (z 104 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.1
  have c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.1
  have c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.2.1
  have c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true) := (ruleClauses _ _ _ _ _ (step2 46)).2.2.2.2.2.2.2
  have c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 46)).1
  have c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.1
  have c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.1
  have c2328 : (z 161 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.1
  have c2329 : (z 161 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.1
  have c2330 : (z 275 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.1
  have c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.2.1
  have c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true) := (ruleClauses _ _ _ _ _ (step3 46)).2.2.2.2.2.2.2
  have c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 46)).1
  have c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.1
  have c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.1
  have c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.1
  have c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.1
  have c2338 : (z 332 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.1
  have c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.2.1
  have c2340 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 274 = true) := (ruleClauses _ _ _ _ _ (step4 46)).2.2.2.2.2.2.2
  have c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 46)).1
  have c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.1
  have c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.1
  have c2344 : (z 275 = true) ∨ (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.1
  have c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.1
  have c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.2.1
  have c2347 : (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 46)).2.2.2.2.2.2.1
  have c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true) := (ruleClauses _ _ _ _ _ (step1 47)).1
  have c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.1
  have c2365 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.2.2.2.2.2.1
  have c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true) := (ruleClauses _ _ _ _ _ (step1 47)).2.2.2.2.2.2.2
  have c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 47)).1
  have c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.1
  have c2369 : (z 219 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.1
  have c2370 : (z 105 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.1
  have c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.1
  have c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.2.1
  have c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true) := (ruleClauses _ _ _ _ _ (step2 47)).2.2.2.2.2.2.2
  have c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 47)).1
  have c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.1
  have c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.1
  have c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.1
  have c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.1
  have c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.1
  have c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.2.1
  have c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true) := (ruleClauses _ _ _ _ _ (step3 47)).2.2.2.2.2.2.2
  have c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 47)).1
  have c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.1
  have c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.1
  have c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.1
  have c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.1
  have c2388 : (z 333 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.1
  have c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.2.1
  have c2390 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 275 = true) := (ruleClauses _ _ _ _ _ (step4 47)).2.2.2.2.2.2.2
  have c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true) := (ruleClauses _ _ _ _ _ (step5 47)).1
  have c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.1
  have c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.1
  have c2394 : (z 276 = true) ∨ (z 332 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 334 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.1
  have c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.2.1
  have c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true) := (ruleClauses _ _ _ _ _ (step5 47)).2.2.2.2.2.1
  have c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true) := (ruleClauses _ _ _ _ _ (step1 48)).1
  have c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.1
  have c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.2.2.2.2.2.1
  have c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true) := (ruleClauses _ _ _ _ _ (step1 48)).2.2.2.2.2.2.2
  have c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 48)).1
  have c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.1
  have c2419 : (z 220 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.1
  have c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.1
  have c2422 : (z 220 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.1
  have c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.2.1
  have c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true) := (ruleClauses _ _ _ _ _ (step2 48)).2.2.2.2.2.2.2
  have c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 48)).1
  have c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.1
  have c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.1
  have c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.1
  have c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.1
  have c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.1
  have c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.2.1
  have c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true) := (ruleClauses _ _ _ _ _ (step3 48)).2.2.2.2.2.2.2
  have c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 48)).1
  have c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.1
  have c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.1
  have c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.1
  have c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.1
  have c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.2.1
  have c2439 : (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 48)).2.2.2.2.2.2.1
  have c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 48)).1
  have c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.1
  have c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.1
  have c2444 : (z 277 = true) ∨ (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.1
  have c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.2.1
  have c2446 : (z 343 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.2.2.1
  have c2447 : (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 48)).2.2.2.2.2.2.1
  have c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true) := (ruleClauses _ _ _ _ _ (step1 49)).1
  have c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.1
  have c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.2.2.2.2.2.1
  have c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true) := (ruleClauses _ _ _ _ _ (step1 49)).2.2.2.2.2.2.2
  have c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 49)).1
  have c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.1
  have c2469 : (z 221 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.1
  have c2470 : (z 107 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.1
  have c2471 : (z 107 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.1
  have c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.1
  have c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.2.1
  have c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true) := (ruleClauses _ _ _ _ _ (step2 49)).2.2.2.2.2.2.2
  have c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 49)).1
  have c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.1
  have c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.1
  have c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.1
  have c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.1
  have c2480 : (z 278 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.1
  have c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.2.1
  have c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true) := (ruleClauses _ _ _ _ _ (step3 49)).2.2.2.2.2.2.2
  have c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 49)).1
  have c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.1
  have c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.1
  have c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.1
  have c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.1
  have c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.1
  have c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.2.1
  have c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true) := (ruleClauses _ _ _ _ _ (step4 49)).2.2.2.2.2.2.2
  have c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true) := (ruleClauses _ _ _ _ _ (step5 49)).1
  have c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.1
  have c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.1
  have c2494 : (z 278 = true) ∨ (z 334 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 336 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.1
  have c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.1
  have c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true) := (ruleClauses _ _ _ _ _ (step5 49)).2.2.2.2.2.1
  have c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true) := (ruleClauses _ _ _ _ _ (step1 50)).1
  have c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.1
  have c2515 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.2.2.2.2.2.1
  have c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true) := (ruleClauses _ _ _ _ _ (step1 50)).2.2.2.2.2.2.2
  have c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 50)).1
  have c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.1
  have c2519 : (z 222 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.1
  have c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.1
  have c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.1
  have c2522 : (z 222 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.1
  have c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.2.1
  have c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true) := (ruleClauses _ _ _ _ _ (step2 50)).2.2.2.2.2.2.2
  have c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 50)).1
  have c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.1
  have c2527 : (z 279 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.1
  have c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.1
  have c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.1
  have c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.1
  have c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.2.1
  have c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true) := (ruleClauses _ _ _ _ _ (step3 50)).2.2.2.2.2.2.2
  have c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 50)).1
  have c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.1
  have c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.1
  have c2536 : (z 222 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.1
  have c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.1
  have c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.1
  have c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.2.1
  have c2540 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 278 = true) := (ruleClauses _ _ _ _ _ (step4 50)).2.2.2.2.2.2.2
  have c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 50)).1
  have c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.1
  have c2543 : (z 345 = true) ∨ (z 335 = true) ∨ (z 337 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.1
  have c2544 : (z 279 = true) ∨ (z 335 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.1
  have c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.1
  have c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.2.1
  have c2547 : (z 335 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 50)).2.2.2.2.2.2.1
  have c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true) := (ruleClauses _ _ _ _ _ (step1 51)).1
  have c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step1 51)).2.1
  have c2565 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step1 51)).2.2.2.2.2.2.1
  have c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true) := (ruleClauses _ _ _ _ _ (step1 51)).2.2.2.2.2.2.2
  have c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 51)).1
  have c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.1
  have c2569 : (z 223 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.1
  have c2570 : (z 109 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.2.1
  have c2571 : (z 109 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.2.2.1
  have c2572 : (z 223 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.2.2.2.1
  have c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.2.2.2.2.1
  have c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true) := (ruleClauses _ _ _ _ _ (step2 51)).2.2.2.2.2.2.2
  have c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 51)).1
  have c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.1
  have c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.1
  have c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.2.1
  have c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.2.2.1
  have c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.2.2.2.1
  have c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.2.2.2.2.1
  have c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true) := (ruleClauses _ _ _ _ _ (step3 51)).2.2.2.2.2.2.2
  have c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 51)).1
  have c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.1
  have c2585 : (z 337 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.2.1
  have c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.2.2.1
  have c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.2.2.2.1
  have c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.2.2.2.2.1
  have c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 51)).2.2.2.2.2.2.1
  have c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true) := (ruleClauses _ _ _ _ _ (step5 51)).1
  have c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true) := (ruleClauses _ _ _ _ _ (step5 51)).2.1
  have c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step5 51)).2.2.1
  have c2594 : (z 280 = true) ∨ (z 336 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 338 = true) := (ruleClauses _ _ _ _ _ (step5 51)).2.2.2.1
  have c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true) := (ruleClauses _ _ _ _ _ (step5 51)).2.2.2.2.1
  have c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true) := (ruleClauses _ _ _ _ _ (step5 51)).2.2.2.2.2.1
  have c2609 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true) := (ruleClauses _ _ _ _ _ (step1 52)).1
  have c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step1 52)).2.1
  have c2615 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step1 52)).2.2.2.2.2.2.1
  have c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true) := (ruleClauses _ _ _ _ _ (step1 52)).2.2.2.2.2.2.2
  have c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 52)).1
  have c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.1
  have c2619 : (z 224 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.1
  have c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.2.1
  have c2621 : (z 110 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.2.2.1
  have c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.2.2.2.1
  have c2623 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.2.2.2.2.1
  have c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true) := (ruleClauses _ _ _ _ _ (step2 52)).2.2.2.2.2.2.2
  have c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 52)).1
  have c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.1
  have c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.1
  have c2628 : (z 167 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.2.1
  have c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.2.2.1
  have c2630 : (z 281 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.2.2.2.1
  have c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.2.2.2.2.1
  have c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true) := (ruleClauses _ _ _ _ _ (step3 52)).2.2.2.2.2.2.2
  have c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 52)).1
  have c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.1
  have c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.1
  have c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.2.1
  have c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.2.2.1
  have c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.2.2.2.1
  have c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.2.2.2.2.1
  have c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true) := (ruleClauses _ _ _ _ _ (step4 52)).2.2.2.2.2.2.2
  have c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 52)).1
  have c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.1
  have c2643 : (z 344 = true) ∨ (z 337 = true) ∨ (z 339 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.2.1
  have c2644 : (z 281 = true) ∨ (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.2.2.1
  have c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.2.2.2.1
  have c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.2.2.2.2.1
  have c2647 : (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 52)).2.2.2.2.2.2.1
  have c2653 : (z 338 = true) ∨ (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true) := (ruleClauses _ _ _ _ _ (step6 52)).2.2.2.2.1
  have c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true) := (ruleClauses _ _ _ _ _ (step1 53)).1
  have c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step1 53)).2.1
  have c2665 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step1 53)).2.2.2.2.2.2.1
  have c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true) := (ruleClauses _ _ _ _ _ (step1 53)).2.2.2.2.2.2.2
  have c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 53)).1
  have c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.1
  have c2669 : (z 225 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.1
  have c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.2.1
  have c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.2.2.1
  have c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.2.2.2.1
  have c2673 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.2.2.2.2.1
  have c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true) := (ruleClauses _ _ _ _ _ (step2 53)).2.2.2.2.2.2.2
  have c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 53)).1
  have c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.1
  have c2677 : (z 282 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.1
  have c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.2.1
  have c2679 : (z 168 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.2.2.1
  have c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.2.2.2.1
  have c2681 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.2.2.2.2.1
  have c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true) := (ruleClauses _ _ _ _ _ (step3 53)).2.2.2.2.2.2.2
  have c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 53)).1
  have c2684 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.1
  have c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.1
  have c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.2.1
  have c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.2.2.1
  have c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.2.2.2.1
  have c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.2.2.2.2.1
  have c2690 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 281 = true) := (ruleClauses _ _ _ _ _ (step4 53)).2.2.2.2.2.2.2
  have c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 53)).1
  have c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.1
  have c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.2.1
  have c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.2.2.1
  have c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.2.2.2.1
  have c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.2.2.2.2.1
  have c2697 : (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 53)).2.2.2.2.2.2.1
  have c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true) := (ruleClauses _ _ _ _ _ (step1 54)).1
  have c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step1 54)).2.1
  have c2715 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step1 54)).2.2.2.2.2.2.1
  have c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true) := (ruleClauses _ _ _ _ _ (step1 54)).2.2.2.2.2.2.2
  have c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 54)).1
  have c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 54)).2.1
  have c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 54)).2.2.2.1
  have c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 54)).2.2.2.2.2.1
  have c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 54)).2.2.2.2.2.2.1
  have c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true) := (ruleClauses _ _ _ _ _ (step2 54)).2.2.2.2.2.2.2
  have c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 54)).1
  have c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.1
  have c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.1
  have c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.2.1
  have c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.2.2.1
  have c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.2.2.2.1
  have c2731 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.2.2.2.2.1
  have c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true) := (ruleClauses _ _ _ _ _ (step3 54)).2.2.2.2.2.2.2
  have c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 54)).1
  have c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.1
  have c2735 : (z 340 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.2.1
  have c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.2.2.1
  have c2737 : (z 226 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.2.2.2.1
  have c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.2.2.2.2.1
  have c2739 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 54)).2.2.2.2.2.2.1
  have c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 54)).1
  have c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 54)).2.1
  have c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step5 54)).2.2.1
  have c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 54)).2.2.2.1
  have c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true) := (ruleClauses _ _ _ _ _ (step5 54)).2.2.2.2.1
  have c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 54)).2.2.2.2.2.1
  have c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true) := (ruleClauses _ _ _ _ _ (step1 55)).1
  have c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step1 55)).2.1
  have c2765 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 114 = true) := (ruleClauses _ _ _ _ _ (step1 55)).2.2.2.2.2.2.1
  have c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true) := (ruleClauses _ _ _ _ _ (step1 55)).2.2.2.2.2.2.2
  have c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 55)).1
  have c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 55)).2.1
  have c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 55)).2.2.2.1
  have c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 55)).2.2.2.2.2.1
  have c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true) := (ruleClauses _ _ _ _ _ (step2 55)).2.2.2.2.2.2.1
  have c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true) := (ruleClauses _ _ _ _ _ (step2 55)).2.2.2.2.2.2.2
  have c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 55)).1
  have c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 55)).2.1
  have c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 55)).2.2.2.1
  have c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 55)).2.2.2.2.2.1
  have c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true) := (ruleClauses _ _ _ _ _ (step3 55)).2.2.2.2.2.2.1
  have c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true) := (ruleClauses _ _ _ _ _ (step3 55)).2.2.2.2.2.2.2
  have c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true) := (ruleClauses _ _ _ _ _ (step4 55)).1
  have c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.1
  have c2785 : (z 341 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.1
  have c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.2.1
  have c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.2.2.1
  have c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.2.2.2.1
  have c2789 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.2.2.2.2.1
  have c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true) := (ruleClauses _ _ _ _ _ (step4 55)).2.2.2.2.2.2.2
  have c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 55)).1
  have c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.1
  have c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.2.1
  have c2794 : (z 284 = true) ∨ (z 340 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.2.2.1
  have c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.2.2.2.1
  have c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.2.2.2.2.1
  have c2797 : (z 340 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 342 = true) := (ruleClauses _ _ _ _ _ (step5 55)).2.2.2.2.2.2.1
  have c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 56)).1
  have c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 56)).2.1
  have c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step1 56)).2.2.2.2.2.2.1
  have c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true) := (ruleClauses _ _ _ _ _ (step1 56)).2.2.2.2.2.2.2
  have c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 56)).1
  have c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 56)).2.1
  have c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 56)).2.2.2.1
  have c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 56)).2.2.2.2.2.1
  have c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true) := (ruleClauses _ _ _ _ _ (step2 56)).2.2.2.2.2.2.1
  have c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true) := (ruleClauses _ _ _ _ _ (step2 56)).2.2.2.2.2.2.2
  have c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 56)).1
  have c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 56)).2.1
  have c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 56)).2.2.2.1
  have c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 56)).2.2.2.2.2.1
  have c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true) := (ruleClauses _ _ _ _ _ (step3 56)).2.2.2.2.2.2.1
  have c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true) := (ruleClauses _ _ _ _ _ (step3 56)).2.2.2.2.2.2.2
  have c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 56)).1
  have c2834 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 56)).2.1
  have c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 56)).2.2.2.1
  have c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 56)).2.2.2.2.2.1
  have c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true) := (ruleClauses _ _ _ _ _ (step4 56)).2.2.2.2.2.2.1
  have c2840 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 284 = true) := (ruleClauses _ _ _ _ _ (step4 56)).2.2.2.2.2.2.2
  have c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 56)).1
  have c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.1
  have c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.2.1
  have c2844 : (z 285 = true) ∨ (z 341 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.2.2.1
  have c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.2.2.2.1
  have c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.2.2.2.2.1
  have c2848 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 341 = true) := (ruleClauses _ _ _ _ _ (step5 56)).2.2.2.2.2.2.2
  have c2857 : (z 286 = true) ∨ (z 289 = true) := (differenceClauses _ _ different).1
  have c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true) := (differenceClauses _ _ different).2
  have c2859 := derive57_2859 z c2858 c44 c148 c96
  have c2860 := derive57_2860 z c2859 c38 c2857 c89 c147
  have c2861 := derive57_2861 z c2858 c37 c95 c142
  have c2862 := derive57_2862 z c2860 c2861 c2857 c43 c90 c141
  have c2864 := derive57_2864 z c2857 c141 c40 c93 c88 c35 c191 c2842 c2791 c2697 c2745 c2784 c2788 c2838 c2739 c2775 c2825 c2689 c2732 c27 c2639 c2646 c2676 c74 c2596 c2625 c125 c137 c2541 c2582 c2588 c181 c188 c234 c2526 c2534 c226 c275 c244 c283 c2475 c2483 c2495 c292 c343 c331 c2446 c2432 c2435 c335 c393 c390 c376 c2391 c2376 c2386 c440 c448 c425 c2325 c2339 c2343 c490 c496 c481 c2289 c2296 c2282 c546 c537 c526 c2242 c2226 c2236 c591 c575 c587 c2191 c2175 c2186 c631 c640 c643 c2139 c2143 c2132 c676 c690 c696 c2089 c2097 c2076 c725 c737 c742 c793 c2039 c2046 c2025 c781 c788 c844 c1996 c1982 c1988 c826 c834 c892 c1941 c1926 c1934 c875 c883 c935 c941 c993 c1875 c1883 c1895 c931 c990 c1040 c1048 c1846 c1832 c1835 c976 c1090 c1096 c1791 c1776 c1786 c1025 c1146 c1725 c1739 c1743 c1081 c1191 c1689 c1696 c1682 c1126 c1137 c1642 c1626 c1636 c1175 c1187 c1591 c1586 c1231 c1240 c1243 c1539 c1543 c1276 c1290 c1296 c1489 c1325 c1342 c1388
  have c2866 := derive57_2866 z c2237 c2284 c2188 c2385 c2231 c2276 c2325
  have c2867 := derive57_2867 z c2084 c2131 c2081 c2031 c1981 c1988 c1883 c1837 c1788 c1831 c1876
  have c2868 := derive57_2868 z c2126 c2075 c2032 c1976 c1986 c1936
  have c2869 := derive57_2869 z c2867 c1784 c1833
  have c2870 := derive57_2870 z c1930 c1878 c1918 c1967 c2023 c2068 c2117 c2173 c2218 c2229 c2267 c2279 c2332 c2335 c2382 c2323 c2434 c2368 c2483 c2535 c2417 c2429 c2584 c2526 c2473 c2685 c2518 c2627 c2567
  have c2871 := derive57_2871 z c2283 c2331 c2280 c2230 c2217 c2174 c2118 c2067 c2024 c1968
  have c2872 := derive57_2872 z c2433 c2268 c2317 c2373 c2377 c2418 c2429 c2467 c2482 c2485 c2523 c2532 c2584 c2568 c2579 c2685 c2629
  have c2873 := derive57_2873 z c2537 c2486 c2481 c2430 c2378 c2374 c2318
  have c2874 := derive57_2874 z c2583 c2417 c2367 c2272 c2321 c2315 c2360 c2409 c2465 c2469 c2510 c2521 c2527 c2559 c2574 c2580 c2622 c2626 c2675 c2636 c2668 c2733 c2728 c2786
  have c2875 := derive57_2875 z c2687 c2733 c2635 c2838 c2786 c2675 c2782
  have c2876 := derive57_2876 z c2838 c2786 c2782 c2726
  have c2877 := derive57_2877 z c2476 c2377 c2874 c2580 c2528 c2524 c2468
  have c2878 := derive57_2878 z c2283 c2871 c2326 c2336 c2229 c2433 c2872 c2873 c2583 c2485 c2875 c2876 c2836 c2733 c2636 c2631 c2682 c2780 c2776 c2877 c2578 c2730 c2717 c2618 c2674
  have c2879 := derive57_2879 z c2283 c2878 c2387 c2335 c2325 c2279 c2230 c2218 c2167 c2124 c2068 c1974 c2017
  have c2880 := derive57_2880 z c2283 c2187 c2084 c1941 c2857 c2842 c2791 c2692 c2641 c2542 c2443 c2491 c2392 c2593 c2743 c141 c40 c93 c88 c35 c191 c1842 c1893 c1791 c2868 c2131 c2182 c2081 c2869 c2031 c1745 c1981 c1988 c1692 c1883 c1641 c2879 c1928 c2870 c1831 c1835 c1880 c1781 c1734 c1867 c1917 c1683 c1824 c1973 c1768 c2018 c1717 c1728 c2067 c1680 c1674 c2123 c1626 c1637 c1618 c2168 c1575 c1584 c1595 c1533 c1567 c2217 c2229 c2273 c1527 c1542 c1524 c2280 c2318 c2367 c1481 c1485 c1491 c1468 c2326 c2375 c2336 c2423 c2427 c1431 c1439 c1443 c1417 c2433 c2468 c2517 c2482 c2485 c1381 c1389 c1396 c1374 c2529 c2573 c2580 c2584 c1338 c1331 c1342 c1318 c2618 c2626 c2675 c2633 c1284 c1278 c1291 c1267 c2667 c2734 c1233 c1245 c1224 c1230 c2723 c2727 c2836 c1192 c1168 c1176 c1187 c2768 c2832 c1141 c1117 c1125 c1134 c2817 c28 c1074 c1077 c1083 c1095 c19 c80 c132 c1018 c1028 c1035 c1042 c993 c66 c138 c188 c967 c981 c988 c117 c180 c233 c244 c924 c930 c934 c945 c173 c226 c275 c286 c292 c868 c876 c883 c892 c843 c218 c334 c341 c817 c825 c837 c795 c267 c383 c394 c774 c777 c784 c742 c323 c327 c442 c728 c685 c368 c379 c491 c643 c429 c544 c488
  have c2881 := derive57_2881 z c2857 c2842 c2791 c2692 c2641 c2542 c2491 c2392 c2341 c2242 c2191 c2145 c2293 c2443 c1992 c2044 c1941 c2084 c2140 c2039 c2866 c2187 c2283 c2880 c1895 c1934 c1938 c1988 c1975 c2031 c2076 c2181 c2226 c2275 c2331 c2335 c2387
  have c2882 := derive57_2882 z c2864 c2857 c2842 c2791 c2692 c2641 c2542 c2491 c2392 c2341 c2242 c2191 c2293 c2097 c2145 c2881 c2046 c2089 c2139 c2184 c2233
  have c2883 := derive57_2883 z c2080 c2076 c2129 c2123 c2168 c2217
  have c2886 := derive57_2886 z c2486 c2476 c2583 c2525 c2875 c2876 c2626 c2836 c2733 c2578 c2682 c2780 c2776 c2730 c2717 c2618 c2674
  have c2887 := derive57_2887 z c2428 c2368 c2372 c2320 c2424 c2360 c2474 c2409 c2524 c2574 c2465 c2580 c2510 c2675 c2559 c2776 c2622 c2728 c2668
  have c2888 := derive57_2888 z c2387 c2332 c2433 c2375 c2277 c2886 c2482 c2485 c2428 c2532 c2584 c2633 c2685 c2734 c2836 c2887 c2317 c2424 c2474 c2524 c2574 c2580 c2675 c2780 c2776 c2728 c2724 c2668
  have c2889 := derive57_2889 z c2479 c2430 c2418 c2367 c2324
  have c2890 := derive57_2890 z c2468 c2517 c2573 c2577 c2629
  have c2891 := derive57_2891 z c2525 c2676 c2629 c2578 c2725 c2778 c2624 c2573 c2522 c2718 c2722 c2472 c2672 c2509 c2616 c2659
  have c2892 := derive57_2892 z c2641 c2542 c2225 c2888 c2326 c2335 c2382 c2278 c2434 c2483 c2535 c2584 c2633 c2685 c2734 c2836 c2889 c2429 c2525 c2890 c2891 c2675 c2577 c2780 c2776 c2728 c2724 c2668 c2617
  have c2893 := derive57_2893 z c2886 c2476 c2429 c2483 c2433 c2525 c2584 c2381 c2685 c2331 c2280 c2890 c2228 c2423 c2268 c2373
  have c2894 := derive57_2894 z c2892 c2893 c2475 c2535 c2434 c2486 c2335 c2377 c2583 c2875 c2876 c2733 c2636 c2631 c2580 c2528 c2524 c2468 c2417
  have c2895 := derive57_2895 z c2434 c2335 c2326 c2378 c2873 c2227 c2374 c2267
  have c2896 := derive57_2896 z c2283 c2641 c2542 c2894 c2426 c2485 c2430 c2584 c2685 c2895 c2535 c2526 c2479 c2627 c2473 c2518 c2567
  have c2897 := derive57_2897 z c2641 c2542 c2283 c2185 c2892 c2896 c2387 c2433 c2335 c2325 c2375 c2279 c2228 c2886 c2274 c2485 c2428 c2482 c2372 c2584 c2368 c2532 c2633 c2685 c2322 c2424 c2734 c2359 c2474 c2836 c2415 c2524 c2574 c2460 c2509 c2580 c2565 c2675 c2610 c2621 c2780 c2724 c2671
  have c2898 := derive57_2898 z c2522 c2571 c2510 c2459 c2416 c2360 c2370 c2320
  have c2899 := derive57_2899 z c2325 c233 c2778 c2041 c2186 c2231 c2133 c2175 c2277 c2898 c2617 c2521 c2718 c2722 c2774 c2670 c2666 c2824 c2710 c2610 c20 c2759 c2815 c2516 c72 c124 c6 c2460 c174 c180 c57 c2409 c230 c275 c115 c2372 c2366 c286 c338 c160 c2267 c2310 c383 c394 c209 c221 c2259 c442 c272 c265 c318 c2216 c2219 c491 c328 c310 c367 c2160 c2170 c376 c359 c415 c2109 c2120 c2127 c425 c436 c419 c460 c471 c2066 c2081 c2085 c2073 c488 c477 c509 c521 c2010 c2020 c2038 c2031 c530 c533 c544 c565 c1959 c1973 c1980 c1984 c1995 c576 c586 c572 c592 c610 c1922 c1916 c1930 c1933 c1942 c625 c634 c618 c641 c659 c1868 c1860 c1875 c1887 c1893 c683 c667 c678 c694 c1817 c1829 c1809 c1834 c1845 c715 c726 c736 c719 c742 c1766 c1780 c1769 c1783 c1792 c760 c775 c784 c771 c791 c1710 c1720 c1725 c1737 c1743 c809 c827 c833 c824 c844 c1659 c1670 c1677 c1684 c1695 c874 c882 c865 c885 c892 c1616 c1630 c1623 c1635 c1642 c932 c924 c910 c938 c1560 c1570 c1576 c1587 c1593 c974 c959 c980 c984 c1520 c1525 c1545 c1534 c1026 c1022 c1033 c1485 c1492 c1477 c1435 c1075 c1068 c1086 c1443 c1389 c1393 c1128 c1134 c1339 c1176 c1183 c1236
  have c2900 := derive57_2900 z c233 c2778 c2041 c2376 c2428 c2479 c2325 c2474 c2423 c2899 c2226 c2235 c2181 c2279 c2134 c2318 c2322 c2083 c2273 c2372 c2309 c2359 c2223 c2266 c2415 c2173 c2210 c2460 c2509 c2123 c2130 c2159 c2521 c2565 c2080 c2025 c2116 c2618 c2610 c2037 c2060 c2070 c2667 c2659 c2715 c1984 c1995 c2009 c2020 c2774 c2760 c1933 c1942 c1966 c1973 c1977 c2824 c2809 c1893 c1910 c1920 c1930 c20 c11 c1859 c1870 c1876 c1825 c1887 c72 c124 c58 c1822 c1816 c1834 c1845 c174 c180 c109 c1768 c1779 c1760 c1783 c1792 c230 c275 c165 c1717 c1726 c1737 c1709 c1743 c286 c338 c210 c221 c1675 c1669 c1684 c1695 c1666 c383 c394 c259 c271 c1623 c1635 c1627 c1642 c1610 c442 c315 c324 c327 c1573 c1593 c1581 c1585 c1559 c491 c360 c371 c380 c1523 c1531 c1543 c1539 c1516 c409 c421 c426 c436 c1473 c1481 c1497 c1489 c1460 c465 c472 c475 c484 c1423 c1431 c1439 c1446 c1409 c510 c518 c528 c533 c544 c1373 c1381 c1388 c1396 c1366 c559 c567 c576 c586 c592 c1323 c1338 c1330 c1310 c615 c619 c625 c634 c641 c1280 c1259 c1270 c660 c671 c677 c683 c694 c1225 c1222 c1216 c709 c721 c732 c735 c742 c1168 c1179 c1160 c765 c774 c782 c788 c1126 c1109 c810 c824 c830 c1069 c859 c871 c876 c968 c922
  have c2901 := derive57_2901 z c2460 c2509
  have c2903 := derive57_2903 z c1176 c1180 c1229 c1223 c1268
  have c2905 := derive57_2905 z c1026 c1030 c1079 c1073 c1118 c1167
  have c2908 := derive57_2908 z c1287 c1333 c1389 c1434
  have c2909 := derive57_2909 z c1325 c2908 c1284 c1337 c1390 c1438 c1487 c1426
  have c2911 := derive57_2911 z c991 c984 c1035 c933 c945 c1026 c975 c892 c841 c742 c795 c834 c838 c887 c881
  have c2913 := derive57_2913 z c634 c638 c586 c526 c582
  have c2914 := derive57_2914 z c637 c586 c581 c530 c478 c418 c474
  have c2915 := derive57_2915 z c788 c784 c736 c732 c676 c625
  have c2916 := derive57_2916 z c529 c478 c473 c422 c370 c310 c366
  have c2917 := derive57_2917 z c676 c680 c628 c624
  have c2919 := derive57_2919 z c1042 c1091 c1144 c1192 c1241 c1294 c1342
  have c2920 := derive57_2920 z c1234 c1187 c1134 c1083 c2919 c994 c1040
  have c2922 := derive57_2922 z c934 c883
  have c2923 := derive57_2923 z c676 c2917 c628 c517 c568
  have c2924 := derive57_2924 z c572 c568 c520 c516 c460 c409
  have c2925 := derive57_2925 z c2922 c938 c886 c882 c826
  have c2926 := derive57_2926 z c886 c937 c881 c830 c778 c774
  have c2927 := derive57_2927 z c1084 c1140
  have c2928 := derive57_2928 z c2927 c1133 c1087 c1036 c1031 c980 c928 c924
  have c2929 := derive57_2929 z c1042 c1091 c2919 c1144 c1238 c1192
  have c2930 := derive57_2930 z c1042 c1181 c2929 c1088 c1131
  have c2933 := derive57_2933 z c468 c2924 c369
  have c2935 := derive57_2935 z c1042 c1091 c2927 c1183 c2919 c1236
  have c2936 := derive57_2936 z c627 c2933 c679 c726 c517 c467 c570 c674 c775 c370 c421 c416 c510 c566 c616 c666 c716 c772 c828 c886 c876 c934 c983 c925 c994 c2935 c1182 c1126 c1032 c1075
  have c2937 := derive57_2937 z c984 c2935 c885 c1182 c1126 c1075 c1032 c976 c925
  have c2938 := derive57_2938 z c941 c2936 c628 c725 c2925 c994 c2937 c983 c886 c937 c2926 c881 c667 c778 c718
  have c2939 := derive57_2939 z c937 c886 c881 c726 c2926 c778 c627 c667 c718
  have c2940 := derive57_2940 z c886 c937 c881 c2939 c725 c828 c628 c679 c2933 c623 c674 c570 c768 c772 c722 c709 c666 c610
  have c2941 := derive57_2941 z c1175 c994 c1042 c2940 c983 c2935 c2920 c1186 c1084 c1088 c1036 c1076
  have c2942 := derive57_2942 z c2922 c938 c2925 c886 c775 c882
  have c2943 := derive57_2943 z c2942 c941 c2938 c2941
  have c2944 := derive57_2944 z c1042 c1176 c1125 c1088 c2929 c1133 c1036 c1082
  have c2945 := derive57_2945 z c941 c833 c2942 c994 c1042 c1091 c2940 c885 c983 c2943 c2944 c2930 c2927 c1133 c1087 c1036 c1126 c1130 c1031 c1180 c1117 c1074 c1018 c967 c978 c924 c876 c868 c777 c817
  have c2946 := derive57_2946 z c2927 c1183 c1144 c1243 c1192 c1348 c1235 c1293
  have c2947 := derive57_2947 z c1130 c1026 c1078 c927 c1074 c967 c1018
  have c2949 := derive57_2949 z c1734 c1738 c1787 c1781
  have c2950 := derive57_2950 z c1181 c1091 c1144 c1134 c1185 c1192 c1035 c1232 c1243 c1238 c1294 c1284 c1333 c1391 c2947 c1128 c1492 c1444 c1386 c1326 c1330 c1280 c1267 c1168 c1224
  have c2951 := derive57_2951 z c983 c1181 c2950 c1088 c1131
  have c2952 := derive57_2952 z c1091 c983 c2946 c2951 c1176 c1125 c1088 c1144 c1186 c1192 c1234 c1241 c1283 c1348 c1391 c1492 c1545 c1444 c1484 c1439 c1388 c1336 c1276 c1332
  have c2953 := derive57_2953 z c1388 c1336 c1332
  have c2954 := derive57_2954 z c1129 c1031 c1124 c1068 c1017 c974 c980 c918 c875 c867 c824 c827 c778
  have c2955 := derive57_2955 z c1175 c1225 c2953 c1283 c1386 c1237 c1326 c1330 c1133 c1278 c1036 c1274 c1218 c2954 c1087
  have c2956 := derive57_2956 z c1144 c1192 c1241 c1348 c1391 c1293 c1492 c1545 c1444 c1484 c1439 c2955 c1185 c1237 c1133 c1036 c1087 c1082 c1031 c1130 c1179 c1118 c1067 c1024 c978 c968 c928
  have c2958 := derive57_2958 z c976 c925
  have c2960 := derive57_2960 z c1884 c1888 c1937 c1976 c1931
  have c2961 := derive57_2961 z c1976 c1980 c2029 c2023
  have c2964 := derive57_2964 z c2949 c1734 c1826 c1787
  have c2965 := derive57_2965 z c1642 c1591 c2956
  have c2966 := derive57_2966 z c2949 c2964 c1875
  have c2968 := derive57_2968 z c2660 c2609
  have c2969 := derive57_2969 z c1084 c1088 c1036 c1032 c2958
  have c2971 := derive57_2971 z c1834 c1737 c1937 c1885 c1875 c1776 c1780 c1829 c1731 c1768 c1681 c1717 c1674 c1631 c1618 c1531 c1567 c1524 c1468 c1478 c1428
  have c2972 := derive57_2972 z c1980 c1976 c1983 c1885 c2087 c1928 c2082 c1968 c2017 c2073 c2118 c2129 c2179
  have c2976 := derive57_2976 z c2276 c2280 c2329 c2323 c2368
  have c2978 := derive57_2978 z c1834 c1984 c1937 c1886 c2085 c1881 c1932 c1776 c1780 c1830 c1817 c1873 c1918 c1979 c1967 c2076 c2961 c2068 c2177 c2117
  have c2979 := derive57_2979 z c2133 c1834 c1783 c1737 c2978 c1983 c1885 c2036 c2087 c2972 c2082 c2031 c1875 c1978 c1776 c1780 c1829 c1823 c1868 c1973 c2018 c2067 c2123 c2130 c2168 c2225 c2217 c2273 c2329
  have c2980 := derive57_2980 z c2041 c1995 c1942 c1843 c2979 c1935 c1833 c2966
  have c2981 := derive57_2981 z c1993 c2034 c1896 c1989 c1939
  have c2982 := derive57_2982 z c983 c2969 c1091 c1642 c2965 c1591 c2952
  have c2983 := derive57_2983 z c1695 c1792 c1745 c1841 c1739 c1942 c1894 c1784 c1995 c1934 c1889
  have c2984 := derive57_2984 z c2133 c2041 c2982 c2983 c1696 c2980 c1791 c2981
  have c2985 := derive57_2985 z c2038 c2034 c2087 c2081 c2126 c2175
  have c2987 := derive57_2987 z c2036 c2087 c2082 c2130 c2179 c2173 c2218
  have c2988 := derive57_2988 z c2041 c2133 c2985 c1995 c1942 c1891 c2984 c1792 c1741
  have c2989 := derive57_2989 z c2085 c1983 c1888 c2960 c1937 c1931 c2025
  have c2990 := derive57_2990 z c2036 c2087 c2987 c2082 c2130 c2267 c2179 c2173
  have c2992 := derive57_2992 z c1983 c2989 c1884
  have c2993 := derive57_2993 z c2992 c1984 c2036 c2087 c1933 c1887 c2082 c2031 c1926 c1930 c1980 c1967 c2023 c2068 c2129 c2226 c2990 c2327
  have c2997 := derive57_2997 z c1441 c1497
  have c2998 := derive57_2998 z c1141 c1197 c1242
  have c2999 := derive57_2999 z c1246 c1144 c1140 c1190
  have c3000 := derive57_3000 z c286 c325 c383 c380 c436
  have c3001 := derive57_3001 z c3000 c226 c285 c282 c332
  have c3002 := derive57_3002 z c380 c426 c436 c527 c383 c467 c286 c373 c230 c323 c273
  have c3003 := derive57_3003 z c523 c617 c568
  have c3004 := derive57_3004 z c3003 c529 c476 c487 c425 c383 c337 c3002 c379
  have c3005 := derive57_3005 z c233 c476 c487 c425 c383 c337 c286 c379 c226 c230 c418 c180 c373 c217 c273
  have c3006 := derive57_3006 z c233 c631 c575 c637 c677 c584 c533 c545 c496 c393 c3004 c3005 c481 c529 c485 c431 c473 c384 c423 c373 c330 c380 c275 c180 c229 c223 c268
  have c3007 := derive57_3007 z c425 c377 c418 c422 c276 c328 c472 c179 c323 c409 c218 c222 c366 c272 c259
  have c3008 := derive57_3008 z c530 c425 c3007 c379 c275 c180 c229 c223 c268 c317
  have c3009 := derive57_3009 z c3008 c518 c567 c623
  have c3010 := derive57_3010 z c2041 c2133 c2985 c1995 c1942 c1891 c1792 c1741 c2980 c1695 c1642 c1591 c2997 c1392 c1341 c341 c2998 c1092 c1041 c2988 c995 c946 c886 c891 c833 c935 c845 c796 c875 c741 c781 c725 c787 c827 c734 c683 c695 c646 c591 c3006 c588 c626 c545 c679 c635 c448 c534 c581 c393 c483 c435 c384 c285 c3009 c478 c528 c523 c568 c673 c767 c718
  have c3011 := derive57_3011 z c341 c394 c384 c435 c285 c377 c425 c328 c374
  have c3012 := derive57_3012 z c483 c3011 c393 c440
  have c3013 := derive57_3013 z c530 c3012 c487 c434 c383 c3001 c286 c374 c230 c318 c267
  have c3014 := derive57_3014 z c341 c394 c3001 c442 c374 c318 c267 c230 c286 c328 c383 c377 c488 c432
  have c3015 := derive57_3015 z c334 c338 c286 c226 c282
  have c3016 := derive57_3016 z c3014 c484 c433
  have c3017 := derive57_3017 z c3015 c468 c417 c3013 c3016
  have c3018 := derive57_3018 z c484 c433
  have c3020 := derive57_3020 z c3018 c486 c383 c526 c430 c337 c478 c376
  have c3023 := derive57_3023 z c632 c679
  have c3024 := derive57_3024 z c626 c675
  have c3025 := derive57_3025 z c1033 c1089 c1134 c1183 c1246 c1145 c1191 c1295 c1239
  have c3026 := derive57_3026 z c1341 c1142 c1191 c1244 c1295 c1239 c1290 c1338 c1388 c1325 c1282 c1226 c1175 c1186 c1138 c1084
  have c3027 := derive57_3027 z c3026 c1145 c1192 c1084 c1140 c1293 c1036 c2958 c1032 c1082 c1132 c1182 c1188 c1283 c1336 c2953 c1276
  have c3028 := derive57_3028 z c2041 c2133 c2985 c1995 c1942 c1891 c1792 c1741 c2980 c1695 c1642 c1591 c2997 c1392 c1492 c1341 c1545 c1444 c1484 c1439 c3010 c3025 c3026 c3027 c1198 c1246 c1146 c1295 c1183 c1234
  have c3029 := derive57_3029 z c1342 c1198 c1246 c1296 c1283 c1339 c1395 c1384 c1492 c1433 c1545 c1489
  have c3030 := derive57_3030 z c2927 c1140 c1033
  have c3031 := derive57_3031 z c1342 c3029 c1145 c1192 c1294 c3030 c1234 c1139 c1238 c1188 c1089 c1036 c1175 c2958 c1032 c1132
  have c3032 := derive57_3032 z c3031 c1347 c1291 c1192 c1146 c1245 c1189 c1239 c1284 c1333 c1389 c1434 c1483 c1539 c1584 c1633
  have c3033 := derive57_3033 z c1243 c1342 c1296 c1284 c1333 c1389 c1396 c1434 c1442 c1483 c1543
  have c3034 := derive57_3034 z c1142 c1185 c1134 c1176 c1083 c1095 c1125 c984 c1042 c933 c991 c2911 c945 c834 c892 c783 c841 c737 c795 c684 c691 c592 c645
  have c3035 := derive57_3035 z c3034 c1187 c1181 c1138 c1084 c1033
  have c3036 := derive57_3036 z c1187 c1182 c1126 c1075 c1136 c1086 c2958 c1032
  have c3037 := derive57_3037 z c3035 c3036 c1134 c1083 c1095 c984 c1042 c933 c991 c945 c834 c892 c783 c841 c737 c795 c684 c742 c691 c592 c645
  have c3038 := derive57_3038 z c1084 c1039 c1093
  have c3039 := derive57_3039 z c3032 c1142 c1191 c3033 c3037 c1183 c3038 c1033 c1089
  have c3040 := derive57_3040 z c1141 c2998 c1197 c1347 c1291
  have c3041 := derive57_3041 z c1092 c1041 c995 c2969 c3030 c1139 c983 c1086 c886 c833 c935 c925 c875 c1026 c1030 c781 c978 c827 c974 c867 c918
  have c3042 := derive57_3042 z c2919 c995 c942 c1234 c1238 c1134 c1186 c1083 c2937
  have c3043 := derive57_3043 z c1133 c1183 c2919 c1236 c984 c2944 c1036 c1087 c933 c1126 c2958 c1130 c834 c1180 c1117 c1074 c1018 c978 c967 c876 c2928 c777 c868 c817
  have c3044 := derive57_3044 z c2041 c2133 c2985 c1995 c1942 c1891 c1792 c1741 c2980 c1695 c1642 c1591 c341 c233 c3015 c394 c442 c491 c3028 c3039 c3040 c1092 c1041 c995 c942 c891 c845 c792 c741 c3041 c1144 c1192 c3042 c3043 c983 c886 c833 c935 c875 c781 c725 c787 c734 c683 c695 c646 c543 c3006 c3024 c679 c635 c534 c581 c483 c435 c384 c285 c3009 c3017 c478 c528
  have c3045 := derive57_3045 z c576 c2923 c477
  have c3046 := derive57_3046 z c925 c1076 c1029 c978 c1178 c973 c1024 c922 c1122 c872 c1118 c909 c1072 c965 c1059
  have c3047 := derive57_3047 z c3046 c1075 c977 c1180 c1128 c1124 c1068 c1017
  have c3048 := derive57_3048 z c1176 c1125
  have c3049 := derive57_3049 z c983 c1085 c886 c935 c925 c875 c776 c829 c3048 c3047 c868 c917 c977 c973 c1029
  have c3050 := derive57_3050 z c783 c735 c693 c689 c592 c646
  have c3051 := derive57_3051 z c1033 c1041 c995 c2919 c1134 c1183 c1236 c3049
  have c3052 := derive57_3052 z c618 c567 c527 c524 c478
  have c3053 := derive57_3053 z c575 c3052 c478 c527 c425 c517 c467 c622 c570 c566 c510 c459 c419 c416 c373 c377 c360 c323 c276 c309 c179 c272 c218
  have c3054 := derive57_3054 z c379 c328 c276 c323 c179 c218 c222 c272 c173 c209 c123 c166 c71 c110 c19 c57 c2773 c12 c2810 c2759 c2722 c2716 c2617 c2660 c2968 c2520 c2566
  have c3055 := derive57_3055 z c377 c275 c180 c229 c223 c268 c317
  have c3056 := derive57_3056 z c491 c1092 c1041 c995 c942 c891 c845 c792 c741 c3050 c738 c834 c695 c935 c598 c875 c543 c776 c785 c731 c684 c633 c585 c534 c483 c435 c384 c3045 c285 c575 c678 c3052 c3053 c3055 c276 c3054 c179 c425 c327 c529 c473 c524 c572 c622 c559 c516 c460 c409 c420 c366 c2916 c318 c259 c267 c173 c216 c123 c160 c71 c109 c19 c64 c2773 c6 c2809 c2766 c2710 c2720 c2670
  have c3059 := derive57_3059 z c825 c776
  have c3065 := derive57_3065 z c298 c242 c191 c2857 c90 c148
  have c3066 := derive57_3066 z c448 c392 c341 c3065
  have c3067 := derive57_3067 z c598 c542 c491 c3066
  have c3068 := derive57_3068 z c748 c692 c641 c3067
  have c3069 := derive57_3069 z c898 c842 c791 c3068
  have c3070 := derive57_3070 z c1048 c992 c941 c3069
  have c3071 := derive57_3071 z c3070 c1041 c995 c942 c891 c3068 c796 c845 c839 c884 c933
  have c3072 := derive57_3072 z c684 c688 c738 c725 c781 c826
  have c3073 := derive57_3073 z c736 c686 c726 c775 c831
  have c3074 := derive57_3074 z c534 c538 c587 c626 c581
  have c3075 := derive57_3075 z c45 c3070 c1041 c1091 c587 c484 c3018 c536 c630 c531 c617 c667 c574 c723 c518 c467 c768 c478 c430 c817 c424 c376 c387 c873 c368 c325 c334 c345 c929 c918 c967 c317 c274 c277 c283 c292 c979 c218 c231 c243 c235 c1035 c1032 c1023 c167 c178 c2858 c189 c193 c1088 c1082 c1068 c124 c131 c147 c139 c1144 c1134 c1129 c1117 c66 c79 c38 c87 c34 c1192 c1183 c1180 c1173 c13 c24 c2841 c2830 c2834 c1241 c2935 c1236 c1226 c1218 c2824 c2776 c2783 c2795 c1348 c1284 c1275 c1267 c1323 c2768 c2725 c2746 c2737 c1391 c1333 c1327 c1368 c1379 c2717 c2688 c2691 c1385 c1417 c1429 c2677 c2674 c2633 c2645 c1443 c1440 c1473 c1482 c2628 c2618 c2596 c2585 c1498 c1490 c1540 c1529 c1518 c2581 c2567 c2541 c1546 c1596 c1588 c1582 c1567 c1623 c2538 c2531 c2524 c2468 c1641 c1634 c1683 c1668 c1630 c2484 c2495 c2433 c2478 c2417 c1694 c1746 c1717 c1676 c1725 c2442 c2428 c2374 c1791 c1736 c1788 c1773 c2391 c2385 c2381 c2328 c2318 c1833 c1777 c1844 c1829 c2339 c2343 c2281 c2267 c1896 c1885 c1882 c2289 c2296 c2238 c2231 c2224 c1938 c2242 c2184 c2178 c2168 c1984 c2191 c2145 c2128 c2085
  have c3076 := derive57_3076 z c391 c633 c680 c3075 c585 c483 c576 c628 c2923 c2917 c3045 c525 c568 c431 c435 c474 c381 c388 c418 c367 c334 c330 c345 c283 c276 c292 c243 c237 c2858 c184 c195 c133 c91
  have c3077 := derive57_3077 z c2858 c142 c89
  have c3078 := derive57_3078 z c2841 c134 c45 c3070 c1041 c1091 c437 c334 c386 c476 c480 c237 c381 c529 c276 c280 c523 c330 c231 c267 c568 c181 c131 c224 c673 c79 c168 c718 c27 c34 c117 c767 c823 c2838 c72 c868 c917 c2783 c2795 c14 c929 c980 c973 c1018 c2746 c2817 c2828 c1036 c1026 c1067 c2691 c2780 c2774 c1084 c1133 c1075 c1127 c1123 c2726 c2675 c2737 c2718 c1144 c1185 c1182 c1168 c1217 c2684 c2667 c1192 c1243 c2929 c1232 c1273 c2633 c2645 c2624 c2568 c2627 c1238 c1348 c1318 c2596 c2585 c2517 c2581 c1284 c1280 c1391 c1367 c2541 c2538 c2531 c1333 c1326 c2484 c2495 c2433 c2480 c2474 c1386 c1375 c1427 c2442 c2426 c2375 c2418 c1444 c1434 c1423 c1485 c2391 c2387 c2367 c1492 c1541 c1468 c1479 c1517 c2334 c2345 c2283 c2324 c2268 c2327 c1529 c1535 c1573 c2292 c2217 c2278 c1582 c1593 c1590 c1618 c1629 c2241 c2235 c2231 c1648 c1640 c1679 c2189 c2193 c2139 c2181 c2174 c1696 c1690 c1738 c2146 c2131 c2118 c1742 c1791 c1784 c1833 c2092 c2081 c2088 c2067 c1844 c1896 c1993 c2030 c2971 c1976
  have c3079 := derive57_3079 z c391 c45 c292 c343 c241 c2858 c3077 c147 c195 c92 c38 c134 c190 c87 c3078 c435 c333 c287 c238 c281 c375 c326
  have c3080 := derive57_3080 z c45 c3071 c3070 c1041 c995 c942 c891 c794 c742 c845 c789 c840 c887 c3072 c3073 c738 c633 c691 c645 c592 c541 c983 c732 c826 c882 c3074 c495 c442 c391 c3076 c626 c575 c678 c587 c483 c3079 c345 c388 c384 c437 c431 c476
  have c3081 := derive57_3081 z c45 c3071 c742 c691 c3070 c1041 c995 c942 c891 c794 c845 c789 c840 c1091 c983 c887 c3072 c645 c592 c541 c3073 c738 c633 c3080 c676 c731 c625 c582 c776 c585 c526 c881 c536 c486 c475 c926 c493 c439 c432 c975 c447 c396 c389 c376 c1035 c1031 c342 c325 c336 c1087 c1076 c291 c282 c288 c1143 c3030 c1125 c226 c245 c234 c1198 c2999 c1190 c1181 c175 c2857 c192 c183 c1292 c1240 c1226 c132 c141 c135 c87 c1341 c1275 c1287 c1331 c74 c35 c42 c1338 c1376 c21 c2832 c2842 c2864 c1394 c1384 c1425 c2838 c2776 c2791 c2692 c2743 c1442 c1433 c1485 c2733 c2725 c2641 c1491 c1540 c1481 c1543 c2685 c2682 c1596 c1590 c1526 c2626 c2636 c1642 c1691 c1575 c2575 c2586 c2593 c1638 c1631 c2532 c2539 c2547 c1684 c1676 c1725 c2476 c2489 c2496 c1744 c1733 c1785 c2425 c2446 c2436 c1792 c1781 c1843 c2388 c2391 c2382 c1837 c1826 c2334 c2345 c2283 c2326 c1893 c1890 c1875 c2292 c2275 c1948 c1940 c1931 c2241 c2235 c1996 c1990 c1976 c2189 c2042 c2088 c2025
  have c3082 := derive57_3082 z c45 c3071 c3070 c1041 c995 c942 c891 c794 c845 c742 c840 c789 c691 c3081 c888 c937 c876 c825 c782 c736 c726 c675 c686 c632 c639 c643 c589 c576 c597 c539 c546 c525 c496 c488 c482 c426 c441 c434 c383 c375 c395 c335 c346 c332 c291 c286 c239 c243 c196 c3077
  have c3083 := derive57_3083 z c45 c3082 c3069 c843
  have c3084 := derive57_3084 z c248 c2857 c192 c96 c141
  have c3088 := derive57_3088 z c45 c592 c693 c684 c786 c832 c782 c726 c675 c632 c635 c576 c586 c525 c539 c543 c482 c496 c489 c442 c426 c436 c391 c375 c386 c339 c343 c332 c289 c297 c276 c239 c246 c225 c196 c2857 c188 c141 c134 c93
  have c3089 := derive57_3089 z c1042 c943 c846 c741 c45 c646 c3088 c541 c591 c695 c738 c690 c639 c788 c775 c725 c876 c682 c925 c626 c575 c981 c988 c586 c538 c532 c1026 c1034 c495 c484 c3018 c476 c1075 c1083 c1094 c442 c393 c425 c1131 c1135 c1146 c382 c385 c1176 c1225 c1187 c1191 c326 c336 c343 c1237 c1281 c1243 c286 c275 c297 c1296 c1290 c1337 c1326 c239 c246 c232 c1342 c1391 c1387 c1375 c196 c2857 c176 c186 c1443 c1440 c1431 c141 c125 c136 c87 c1498 c1490 c1476 c80 c35 c42 c1540 c1546 c1525 c22 c2842 c2864 c1596 c1581 c1588 c1626 c2825 c2836 c2791 c2692 c2743 c1641 c1634 c1683 c1675 c1731 c2782 c2734 c2876 c2641 c1694 c1746 c1735 c1776 c2675 c2683 c1791 c1787 c1837 c1825 c2635 c2632 c1843 c1896 c1890 c1881 c2589 c2593 c2576 c2525 c1942 c1937 c1926 c2539 c2547 c2482 c1991 c1975 c1987 c2031 c2489 c2496 c2426 c2043 c2040 c2087 c2076 c2446 c2436 c2386 c2098 c2146 c2140 c2125 c2391 c2339 c2234 c2188
  have c3090 := derive57_3090 z c634 c590 c695 c591
  have c3091 := derive57_3091 z c689 c734
  have c3092 := derive57_3092 z c45 c886 c996 c1042 c943 c897 c846 c839 c796 c741 c3089 c3091 c683 c788 c736 c825 c776
  have c3093 := derive57_3093 z c45 c886 c3092 c938 c3069 c875 c891 c843 c832 c839 c796 c742 c789 c776 c691 c736 c725 c688 c682 c645 c634 c626 c575 c592 c583 c532 c535 c541 c486 c476 c493 c436 c425 c447 c396 c389 c382 c342 c291 c326 c336 c286 c239 c243 c196 c3077
  have c3094 := derive57_3094 z c45 c3093 c940 c3069 c941 c994 c1042
  have c3095 := derive57_3095 z c789 c793 c739 c747 c689
  have c3096 := derive57_3096 z c3095 c836 c784 c795 c832 c742 c776 c685 c725
  have c3097 := derive57_3097 z c45 c3096 c836 c784 c795 c832 c733 c742 c776 c693 c687 c639 c643 c682 c597 c589 c546 c626 c575 c539 c492 c441 c532 c486 c476 c436 c425 c393 c389 c382 c346 c339 c326 c292 c275 c241 c238 c3077 c195
  have c3098 := derive57_3098 z c886 c45 c3094 c3070 c1091 c1041 c946 c843 c3082 c993 c990 c892 c3096 c3097 c838 c789 c793 c825 c875 c782 c739 c747 c726 c931 c696 c646 c675 c976 c1025 c591 c632 c638 c1037 c1081 c1088 c576 c584 c533 c1126 c1134 c1144 c525 c545 c485 c482 c496 c1175 c1183 c1192 c441 c436 c426 c2946 c1243 c1231 c1235 c393 c389 c375 c1342 c1276 c1325 c1290 c346 c332 c339 c1337 c292 c286 c276 c1390 c1396 c1381 c241 c236 c225 c182 c1446 c1426 c1475 c1437 c2858 c3077 c189 c126 c136 c1491 c1487 c147 c87 c73 c1540 c1543 c1531 c38 c28 c2826 c34 c1596 c1590 c1576 c1625 c2841 c2775 c2834 c1642 c1691 c1637 c1688 c2783 c2795 c1681 c1744 c1734 c2746 c2732 c2735 c1726 c1792 c1783 c2691 c2686 c2676 c1775 c1841 c2639 c2643 c2625 c1831 c1835 c2589 c2596 c2582 c2526 c1887 c1876 c1893 c2542 c2536 c2475 c1940 c1925 c1948 c2491 c2486 c1996 c1990 c1981 c2439 c2432 c2443 c2042 c2037 c2026 c2386 c2376 c2091 c2087 c2346 c2325 c2143 c2140 c2288 c2190
  have c3099 := derive57_3099 z c198 c3077
  have c3100 := derive57_3100 z c348 c292 c241 c3099
  have c3101 := derive57_3101 z c498 c442 c391 c3100
  have c3102 := derive57_3102 z c648 c592 c541 c3101
  have c3103 := derive57_3103 z c798 c742 c691 c3102
  have c3104 := derive57_3104 z c242 c293 c191 c2857 c90 c94 c145 c139 c184 c233
  have c3105 := derive57_3105 z c2857 c244 c192 c239 c290 c141 c93 c134 c138 c188 c175 c231 c276 c325 c337 c381 c434 c426 c535 c475
  have c3106 := derive57_3106 z c491 c392 c443 c341 c3104 c295 c3105 c246 c289 c383 c334
  have c3107 := derive57_3107 z c2858 c342 c291 c245 c239 c189 c146 c37 c3077 c139 c97 c593 c591 c3101 c642 c491 c445 c394 c440 c389 c338 c288 c325 c275 c381 c232 c426 c176 c487 c475 c125 c584 c531 c86 c80 c633 c576 c30 c22 c625 c681 c2833 c2845 c2825 c726 c685 c737 c2796 c2782 c2785 c775 c787 c743 c2741 c2726 c2736 c2675 c831 c876 c846 c3103 c2686 c2693 c925 c892 c840 c2639 c2646 c2632 c941 c887 c937 c2592 c2576 c2586 c2525 c990 c993 c981 c2541 c2536 c2482 c1040 c1046 c1092 c1026 c2489 c2493 c2426 c2375 c1141 c1087 c1075 c2439 c2447 c2396 c2386 c2332 c1131 c1138 c2342 c2338 c2284 c2276 c2225 c1176 c1225 c1184 c1194 c2291 c2233 c2182 c1233 c1242 c1291 c2245 c2196 c2126 c1281 c1285 c2185 c2141 c2075 c1326 c1337 c1343 c2136 c1387 c1375 c1398 c2089 c2093 c1446 c1440 c1431 c1496 c2046 c2032 c2039 c1541 c1487 c1476 c1992 c1986 c2868 c1537 c1525 c1941 c1893 c1593 c1590 c1581 c1626 c1889 c1640 c1646 c1675 c1839 c1692 c1738
  have c3108 := derive57_3108 z c533 c583 c37 c384 c436 c487 c287 c431 c482 c326 c330 c380 c281 c367 c317 c231 c423 c274 c181 c131 c468 c218 c79 c86 c517 c529 c167 c34 c573 c580 c124 c2833 c2845 c618 c667 c626 c3024 c636 c66 c2796 c723 c684 c733 c694 c13 c24 c2741 c768 c727 c742 c2824 c2830 c817 c782 c785 c791 c2768 c2776 c2787 c829 c843 c840 c2717 c2725 c2734 c873 c882 c890 c896 c2677 c2674 c2683 c2695 c929 c918 c967 c938 c942 c2635 c2628 c2618 c2646 c979 c1023 c984 c991 c2581 c2588 c2567 c2591 c1068 c1033 c1030 c1044 c2534 c2524 c2468 c2530 c2545 c1117 c1086 c1076 c1092 c2483 c2417 c2476 c2492 c1134 c1125 c1141 c2425 c2437 c2441 c1183 c1194 c1177 c1173 c2374 c2384 c2377 c2395 c1242 c1291 c1235 c1232 c1218 c2328 c2318 c2333 c2342 c1288 c1282 c1267 c1323 c2281 c2267 c2285 c2291 c2243 c1334 c1344 c1330 c1368 c2231 c2224 c2239 c1383 c1392 c1376 c1417 c2181 c2168 c2189 c2196 c1443 c1425 c1436 c1473 c1477 c2131 c2138 c2117 c2142 c1484 c1494 c1533 c1529 c1518 c2088 c2080 c1542 c1593 c1585 c1582 c1567 c1623 c2033 c2026 c1640 c1632 c1643 c1668 c1679 c1987 c1690 c1729 c1934 c1746 c1788 c1883
  have c3109 := derive57_3109 z c595 c641 c543 c3108 c383 c485 c288 c337 c331 c425 c376
  have c3110 := derive57_3110 z c97 c433 c383 c534 c288 c337 c543 c590 c486 c331 c276 c642 c376 c225 c182 c691 c481 c126 c526 c575 c73 c84 c631 c676 c638 c28 c34 c725 c684 c733 c2826 c2834 c2845 c781 c744 c2775 c2783 c2792 c826 c875 c792 c785 c2735 c2732 c2741 c841 c837 c2689 c2693 c2676 c890 c893 c2639 c2646 c2625 c931 c940 c996 c948 c2592 c2582 c2588 c2526 c976 c1025 c987 c1042 c2541 c2534 c2475 c1037 c1081 c1088 c1091 c2483 c2495 c1126 c1134 c1144 c2432 c2435 c2442 c2393 c1175 c1183 c1192 c2386 c2376 c1231 c1241 c1235 c2339 c2343 c2325 c1276 c1325 c1290 c1293 c2289 c2282 c2297 c2246 c1337 c1346 c2236 c2226 c2192 c1381 c1388 c1392 c2186 c2175 c2141 c1426 c1475 c1434 c1441 c2138 c2132 c1483 c1494 c2084 c2095 c2076 c1531 c1542 c1535 c2033 c2042 c2025 c1576 c1587 c1591 c1991 c1985 c1982 c1637 c1643 c1939 c1926 c1690 c1698 c1896 c1875 c1740 c1838
  have c3113 := derive57_3113 z c1541 c1444 c1495 c1439 c2955 c2953 c1336 c1276
  have c3114 := derive57_3114 z c3113 c1548 c1492
  have c3115 := derive57_3115 z c1384 c2953 c1336 c2955 c1276
  have c3116 := derive57_3116 z c1276 c1280 c1228 c1224 c1168 c1117
  have c3117 := derive57_3117 z c2483 c2533 c2431 c2637 c2476 c2581
  have c3118 := derive57_3118 z c2376 c2325 c2588 c2545 c2492 c2441 c3117 c2438 c2395 c2342 c2291 c2196 c2142 c2243 c2234 c2283 c2187 c2384 c2226 c2230 c2485 c2427 c2279 c2273 c2367 c2318
  have c3119 := derive57_3119 z c2525 c2476
  have c3120 := derive57_3120 z c2797 c2861 c2842 c2857
  have c3121 := derive57_3121 z c2545 c2591 c2695 c2741 c2643 c3120
  have c3126 := derive57_3126 z c2858 c90 c141
  have c3129 := derive57_3129 z c3077 c2858 c38 c144 c2848 c2845 c30 c2840 c139 c2794 c2784 c184 c195 c2733 c2744 c245 c233 c2690 c2634 c2696 c296 c289 c2583 c2642 c2591 c342 c334 c2543 c2540 c391 c383 c2494 c2484 c2433 c439 c443 c2444 c2390 c2396 c484 c495 c2334 c2283 c2342 c533 c545 c2243 c2291 c596 c589 c2240 c642 c634 c683 c2184 c2133 c2194 c691 c739 c743 c2096 c2144 c784 c795 c2042 c2090 c833 c845 c1991 c2034 c896 c889 c1983 c942 c934 c983 c1940 c1943 c991 c1043 c1884 c1833 c1894 c1039 c1844 c1790 c1796 c1084 c1133 c1095 c1734 c1683 c1742 c1691 c1145 c1189 c1196 c1640 c1643 c1234 c1242 c1291 c1584 c1594 c1283 c1533 c1339 c1343 c1496 c1395
  have c3130 := derive57_3130 z c3077 c2858 c38 c144 c3129 c86 c2845 c82 c34 c73 c131 c176 c140 c190 c237 c225 c281 c326 c375 c21 c2832 c2776 c2725 c2839 c2789 c2736 c2682 c2626 c2575 c2848 c2796 c2696 c2653 c2746 c196 c2641 c2688 c242 c293 c2634 c288 c2583 c2595 c334 c344 c2546 c2532 c2535 c383 c392 c441 c2491 c2476 c2486 c431 c435 c490 c2439 c2425 c2443 c476 c493 c540 c2389 c2396 c2382 c525 c548 c596 c2336 c2342 c2326 c581 c590 c642 c2286 c2293 c2275 c626 c3024 c637 c691 c2243 c2239 c2232 c687 c731 c2197 c2189 c2176 c740 c743 c776 c3059 c2139 c2146 c2125 c796 c787 c837 c881 c2096 c2082 c2088 c842 c893 c926 c2041 c2026 c2034 c888 c944 c975 c1975 c1983 c1995 c934 c983 c992 c1035 c1031 c1932 c1935 c1946 c1043 c1090 c1093 c1076 c1886 c1876 c1891 c2927 c1148 c1125 c1181 c1843 c1839 c1825 c1796 c1190 c1196 c1226 c1789 c1782 c1742 c1691 c1246 c1237 c1291 c1275 c1736 c1726 c1287 c1675 c1686 c1340 c1343 c1331 c1632 c1639 c1390 c1396 c1376 c1586 c1442 c1425 c1488
  have c3131 := derive57_3131 z c3077 c2858 c2845 c38 c2848 c144 c3129 c2839 c86 c82 c2789 c34 c140 c21 c73 c2832 c190 c131 c2776 c176 c2725 c2736 c225 c237 c2682 c281 c2626 c2575 c326 c375 c3130 c2742 c3120 c2693 c2688 c97 c246 c2645 c2634 c3099 c292 c341 c288 c2592 c2583 c334 c2541 c2535 c2532 c383 c394 c2489 c2493 c2476 c446 c431 c435 c2436 c2447 c2425 c491 c487 c476 c2389 c2396 c2346 c2382 c543 c540 c525 c2336 c2291 c2326 c590 c596 c581 c2286 c2239 c2275 c637 c642 c626 c3024 c2243 c2189 c2196 c2232 c693 c687 c731 c2142 c2176 c740 c743 c776 c3059 c2091 c2125 c2136 c787 c846 c3103 c837 c881 c2082 c2088 c892 c888 c926 c2026 c2034 c2045 c941 c934 c983 c975 c1975 c1983 c1992 c994 c1046 c1035 c1031 c1932 c1935 c1943 c1091 c1087 c1076 c1886 c1876 c1893 c2927 c1143 c1125 c1181 c1839 c1825 c1847 c1796 c1190 c1196 c1226 c1789 c1782 c1742 c1691 c1237 c1242 c1291 c1275 c1736 c1726 c1287 c1675 c1686 c1340 c1343 c1331 c1632 c1639 c1390 c1376 c1586 c1446 c1425 c1488
  have c3132 := derive57_3132 z c2953 c1384
  have c3133 := derive57_3133 z c2634 c2583 c3077 c2858 c92 c2784 c2737 c2686 c2833 c32 c2732 c2681 c88 c2826 c2830 c146 c140 c28 c2780 c98 c190 c80 c2817 c2767 c196 c246 c132 c19 c2724 c291 c182 c66 c2668 c2617 c232 c238 c117 c2628 c2580 c2574 c288 c173 c2537 c2526 c2518 c333 c344 c218 c2484 c2433 c2495 c2475 c2467 c2424 c396 c441 c267 c279 c2442 c2427 c2378 c2368 c2317 c330 c323 c2391 c2385 c2331 c2274 c2218 c376 c386 c368 c2339 c2343 c2281 c2228 c2178 c2167 c425 c434 c417 c473 c2289 c2296 c2238 c2124 c483 c494 c477 c518 c529 c2242 c2184 c2133 c2068 c546 c535 c567 c588 c582 c2191 c2130 c2017 c591 c630 c634 c683 c623 c2145 c2087 c2076 c644 c676 c725 c736 c668 c2092 c2034 c2025 c692 c784 c717 c2041 c1983 c1995 c1977 c1974 c741 c833 c773 c818 c777 c1942 c1931 c1935 c1918 c794 c867 c829 c1891 c2992 c1881 c1867 c842 c885 c882 c1845 c1834 c1824 c1830 c891 c943 c932 c923 c1792 c1783 c1768 c1776 c1725 c940 c996 c990 c982 c968 c1741 c1717 c1674 c1737 c1042 c1091 c1032 c1038 c1017 c1677 c1695 c1684 c1088 c1133 c1073 c1080 c1635 c1628 c1642 c1591 c1144 c1118 c1126 c1175 c1585 c1192 c1167 c1186 c2929 c1238 c1543 c1539 c1227 c1283 c1489 c3132
  have c3134 := derive57_3134 z c2685 c2783 c30 c34 c2836 c2832 c2776 c2725
  have c3135 := derive57_3135 z c291 c32 c2826 c2830 c2778 c28 c2818 c80 c13 c132 c71 c182 c118 c232 c238 c167 c288 c223 c333 c344 c268 c279 c317 c396 c441 c329 c373 c382 c385 c418 c467 c429 c438 c479 c523 c3003 c484 c494 c535 c568 c530 c542 c576 c586 c591 c625 c634 c683 c644 c673 c677 c692 c718 c732 c735 c741 c779 c793 c790 c832 c840 c846 c882 c892 c938 c941 c3083 c994 c1042
  have c3136 := derive57_3136 z c333 c386 c437 c381 c330 c280 c267 c224 c168 c117 c72 c14
  have c3137 := derive57_3137 z c784 c846 c98 c684 c736 c633 c3095 c892 c941 c587 c536 c582 c676 c732 c782 c832 c882 c938 c3083 c994 c1042
  have c3138 := derive57_3138 z c887 c3098
  have c3139 := derive57_3139 z c98 c3138 c784 c3137 c696 c738 c742 c3072 c3073
  have c3140 := derive57_3140 z c675 c778 c983 c526 c629 c578 c425 c427 c573 c624 c376 c718 c722 c279 c672 c774 c709 c659 c824 c765 c616 c874 c810 c560 c924 c930 c859 c509 c520 c980 c1025 c915 c466 c418 c1036 c960 c971 c410 c367 c1084 c1133 c1094 c1009 c1021 c359 c273 c1142 c1077 c1074 c1065 c316 c223 c1191 c1124 c1130 c1110 c260 c209 c173 c1186 c1176 c1159 c1171 c166 c123 c1244 c1234 c1225 c1215 c1222 c1260 c110 c71 c1292 c1285 c1268 c1278 c1309 c57 c2823 c1341 c1317 c1336 c1326 c1365 c12 c1377 c1394 c1384 c1369 c1421 c1410 c2810 c1435 c1442 c1427 c1474 c1459 c2759 c2770 c1491 c1485 c1482 c1524 c1515 c2722 c2716 c1540 c1543 c1532 c1571 c1560 c2668 c2679 c2617 c2660 c2968 c1596 c1590 c1582 c1609 c1621 c2626 c2575 c2566 c2569 c2510 c1642 c1691 c1638 c1632 c1665 c1680 c1674 c2587 c2538 c2520 c2527 c2459 c1684 c1710 c1726 c1721 c2483 c2473 c2480 c2422 c1744 c1733 c1759 c1771 c1775 c2416 c2426 c2375 c2437 c2368 c2317 c1792 c1786 c1815 c1824 c2360 c2384 c2329 c1838 c1827 c1860 c1871 c2309 c2333 c2276 c1880 c1909 c1921 c2266 c2269 c2210 c2287 c1926 c1972 c2220 c2170 c2234 c2018 c2177 c2123
  have c3141 := derive57_3141 z c983 c2633 c376 c428 c479 c279 c423 c474 c318 c322 c372 c273 c309 c359 c223 c266 c415 c173 c210 c460 c123 c159 c509 c521 c71 c116 c565 c618 c2823 c58 c610 c667 c5 c659 c774 c2816 c715 c760 c824 c2760 c2770 c809 c874 c2709 c2720 c2673 c865 c924 c930 c2666 c2677 c2623 c2630 c910 c980 c1025 c2610 c2576 c2587 c959 c971 c1036 c2570 c2559 c2525 c2534 c1022 c1015 c1060 c1084 c1133 c1094 c2522 c2516 c2483 c2495 c1068 c1078 c1109 c1142 c2479 c2468 c2460 c2446 c1117 c1126 c1175 c1169 c1165 c1191 c2426 c2375 c2437 c2417 c2409 c2391 c1186 c1227 c1224 c1210 c1259 c2384 c2366 c2369 c1244 c1234 c1274 c1280 c1322 c1315 c2333 c2345 c2310 c2327 c2323 c2273 c1292 c1285 c1336 c1326 c1368 c1360 c1409 c2296 c2259 c2216 c2281 c2285 c2223 c1341 c1394 c1384 c1375 c1417 c1465 c2160 c2170 c2238 c2231 c2180 c1442 c1433 c1428 c2109 c2120 c2066 c2184 c2133 c2126 c1491 c1486 c1476 c1469 c2072 c2010 c2087 c2075 c1544 c1534 c1521 c2018 c1967 c1959 c2034 c2029 c2961 c1592 c1583 c1577 c1983 c1925 c1919 c1641 c1635 c1937 c1873 c1690 c1884 c1833 c1830 c1787
  have c3142 := derive57_3142 z c375 c477 c329 c280 c323 c368 c417
  have c3143 := derive57_3143 z c526 c625 c627 c676 c3141 c778
  have c3144 := derive57_3144 z c483 c591 c98 c3138 c2633 c846 c888 c934 c3082 c3139 c789 c733 c836 c839 c696 c831 c882 c891 c742 c944 c643 c685 c992 c634 c535 c3142 c3143 c525 c3140 c780 c676 c728 c577 c724 c668 c617
  have c3146 := derive57_3146 z c434 c438 c386 c382 c326
  have c3147 := derive57_3147 z c329 c280 c268 c217 c174 c118 c65 c20
  have c3148 := derive57_3148 z c840 c3095
  have c3149 := derive57_3149 z c644 c692 c741 c3148 c794 c835
  have c3150 := derive57_3150 z c584 c588 c536 c532 c476
  have c3151 := derive57_3151 z c1172 c1168 c1120 c1060 c1116
  have c3152 := derive57_3152 z c1636 c1533 c1436 c1487 c1378 c1482 c1374 c1576 c1424 c1530 c1474
  have c3153 := derive57_3153 z c3152 c1534 c1638 c1586 c1435 c1582 c1426 c1475
  have c3154 := derive57_3154 z c3153 c1634 c1583
  have c3155 := derive57_3155 z c1484 c1488 c1436 c1432
  have c3167 := derive57_3167 z c2384 c2388 c2437 c3119 c2431
  have c3168 := derive57_3168 z c2137 c2131 c2179 c2088 c2081 c2034 c2045 c1983 c1992 c1941 c1895 c1937 c1980 c1976 c2030 c2017 c2073 c2118
  have c3169 := derive57_3169 z c2091 c2225 c3168 c2084 c2135 c2033 c2045 c2126 c2075 c1996 c1941 c1895 c1938 c1934 c1981 c1987
  have c3170 := derive57_3170 z c2091 c2084 c2135 c2033 c2045 c1996 c1941 c1895 c1938 c1934 c1987 c1981 c2026 c2075
  have c3172 := derive57_3172 z c2234 c2283
  have c3175 := derive57_3175 z c2626 c2630 c2679 c2673 c2718
  have c3176 := derive57_3176 z c2718 c2722 c2772 c2759 c2815 c6 c57 c115 c160 c209 c265
  have c3177 := derive57_3177 z c409 c360
  have c3178 := derive57_3178 z c3170 c3169 c2137 c2276 c2176 c2180 c2377 c2229 c2223 c2268 c2317
  have c3179 := derive57_3179 z c1791 c1694 c1745 c3154 c1689 c1267 c1318 c1378 c1426 c1475 c1436 c1533 c1638 c1586 c1582
  have c3180 := derive57_3180 z c3179 c1798 c1742
  have c3182 := derive57_3182 z c3119 c2480 c2529 c2523 c2568
  have c3183 := derive57_3183 z c2572 c2568 c2968 c2621 c2615
  have c3184 := derive57_3184 z c2326 c2330 c2379 c2373
  have c3185 := derive57_3185 z c2333 c2287 c2234 c2183 c2195 c2146 c3178
  have c3186 := derive57_3186 z c2326 c3184 c2379 c2418 c2467
  have c3187 := derive57_3187 z c1384 c1333 c1326 c1287 c1234 c1183 c1146 c1275 c1229 c3180 c1176 c1641 c1137 c1094 c1191 c1296 c1244 c1341 c1446 c1491 c1544
  have c3188 := derive57_3188 z c1491 c1544
  have c3189 := derive57_3189 z c3188 c1542 c1497
  have c3190 := derive57_3190 z c1041 c1384 c1333 c1326 c1287 c1234 c1183 c1146 c98 c3187 c1227 c3189 c1591 c2997 c1395 c1342 c1291 c1192 c1093 c1135 c1084 c1126 c985 c1075 c976
  have c3191 := derive57_3191 z c1041 c1384 c1333 c1326 c1287 c1234 c1183 c1146 c3190 c1439 c1533 c1593 c1492 c1446 c1392 c1341 c1293 c1244
  have c3192 := derive57_3192 z c1094 c1140
  have c3193 := derive57_3193 z c1384 c1333 c1041 c1326 c1287 c1234 c1183 c1146 c3191 c3192 c1191 c1296 c1244 c1341 c1446 c1394 c1491 c1544 c1592
  have c3194 := derive57_3194 z c1234 c1183 c3192 c1093 c1135
  have c3195 := derive57_3195 z c1384 c1333 c1041 c98 c3193 c1325 c1282 c1226 c1175 c3194 c1290 c1236 c1243 c1186 c1146
  have c3196 := derive57_3196 z c1340 c1337 c1293 c1192 c1093 c1136 c1176 c1225 c1281
  have c3197 := derive57_3197 z c3098 c939
  have c3198 := derive57_3198 z c98 c1041 c1146 c993 c1176 c1132 c1225 c1076 c1025 c1281 c1326 c982 c1387 c1375 c926 c1431 c875 c1476 c1525 c3197 c934 c2922 c945 c985 c832 c843 c892 c1084 c776 c835 c1093 c725 c789 c3095 c736 c793 c1192 c682 c688 c696 c1293 c626 c636 c646 c1348 c1396 c586 c575 c591 c1446 c1438 c543 c532 c539 c1491 c1484 c1533 c476 c496 c486 c1596 c3189 c1581 c425 c442 c436 c1641 c1585 c1626 c382 c388 c391 c1637 c1675 c326 c334 c345 c1693 c1690 c275 c283 c292 c1746 c1740 c1731 c232 c235 c243 c193 c1792 c1841 c1776 c1787 c176 c186 c139 c2858 c147 c1825 c1837 c125 c87 c38 c1893 c1881 c1890 c80 c22 c2841 c1948 c1937 c1926 c32 c2825 c1996 c1990 c1975 c2836 c2042 c2038 c2031 c2789 c2793 c2782 c2091 c2084 c2076 c2746 c2739 c2726 c2133 c2144 c2125 c2692 c2641 c2686 c2675 c2196 c2185 c2181 c2638 c2241 c2237 c2584 c2595 c2290 c2293 c2533 c2346 c2493 c2392
  have c3199 := derive57_3199 z c1041 c1146 c1188 c1184 c98 c1243 c1290 c3196 c3198 c1136 c1175 c1093 c1238 c1192
  have c3200 := derive57_3200 z c948 c892 c3103 c841
  have c3201 := derive57_3201 z c2922 c934 c45 c1186 c1134 c1083 c1037 c986 c981 c1032 c1126 c1130 c1080 c1067 c1024 c968 c928 c917 c880 c874 c837 c826 c818 c784 c733 c795 c775 c767 c742 c693 c724 c727 c678 c668 c685 c631 c617 c643 c639 c574 c597 c589 c581 c518 c528 c539 c546 c478 c467 c488 c496 c441 c438 c424 c430 c395 c383 c3020 c368 c317 c376 c342 c284 c277 c325 c291 c245 c233 c274 c192 c2857 c228 c141 c93 c181 c138
  have c3202 := derive57_3202 z c3201 c1133 c1034 c1090
  have c3203 := derive57_3203 z c993 c892 c841 c3200 c943 c45 c1041 c3202 c1146 c1184 c3199 c1188 c1240 c1237 c1191 c3048 c1094 c1034 c1038 c986 c1026
  have c3205 := derive57_3205 z c138 c181
  have c3208 := derive57_3208 z c281 c285 c326 c337 c375 c431 c390
  have c3209 := derive57_3209 z c2857 c3126 c148 c96 c152 c93 c183 c87 c42 c2842 c2791 c2864 c2692 c2641 c2743 c35 c137 c233 c191 c244 c292 c341 c3208 c286 c275 c225 c334 c179 c131 c383 c394 c79 c27 c442 c2831 c2838 c491 c488 c2733 c544 c592 c641 c742 c694 c2913 c533 c436 c376 c380 c328 c324 c268 c174 c118 c65 c20 c2818 c2778 c2767 c2724 c2730 c2668 c2687 c2676 c2617 c2634 c2625 c2577 c2574 c2518 c2583 c2595 c2535 c2531 c2467 c2542 c2481 c2493 c2488 c2430 c2445 c2434 c2383 c2376 c2392 c2343 c2337 c2295 c2284 c2242 c2882 c2897 c2143
  have c3210 := derive57_3210 z c341 c394 c442 c491 c275 c328 c432 c436 c475 c379 c3018 c533 c323 c3011 c544 c218 c222 c592 c272 c641 c259 c315 c742 c3177 c694 c472 c634 c528 c586
  have c3211 := derive57_3211 z c286 c275 c225 c334 c179 c383 c3210 c425 c376
  have c3212 := derive57_3212 z c2857 c3126 c148 c93 c183 c137 c233 c191 c244 c292 c341 c96 c152 c3209 c3211 c281 c285 c326 c337 c425 c393 c390 c476 c3066 c440 c525 c496 c490 c542 c537 c591 c588 c581 c644 c634 c3074 c3024 c692 c683 c735 c731 c793 c790 c3059 c840 c846 c888 c892 c934 c941 c3083 c994 c1042
  have c3213 := derive57_3213 z c241 c3084 c3212 c302 c3066 c3068 c496 c546 c741 c3090 c588
  have c3214 := derive57_3214 z c233 c281 c326 c425 c476 c525 c226 c175 c183 c132 c74 c21 c2857 c3126 c241 c285 c3084 c192 c292 c337 c93 c341 c393 c87 c440 c35 c487 c2832 c537 c2776 c2725 c581 c626 c3024 c3213 c97 c2846 c446 c43 c492 c543 c2792 c2839 c593 c590 c2741 c2786 c3102 c640 c2736 c696 c738 c690 c2693 c2682 c2689 c742 c791 c784 c731 c2626 c2575 c2636 c2646 c833 c844 c776 c3059 c2586 c2592 c896 c885 c881 c2543 c2532 c2538 c941 c937 c990 c926 c975 c2476 c2425 c2484 c2433 c2495 c993 c1046 c1031 c2382 c2393 c2442 c1040 c1092 c1076 c2326 c2275 c2385 c1087 c1141 c1137 c1125 c2343 c2339 c1190 c1193 c1181 c2297 c2289 c1248 c1240 c1226 c2239 c2246 c2232 c1290 c1296 c1275 c1331 c2196 c2186 c2176 c1346 c1338 c1376 c2141 c2136 c2125 c1391 c1384 c1425 c2089 c2093 c2082 c1433 c1444 c1485 c2046 c2039 c2026 c1496 c1481 c1541 c1537 c1992 c1941 c1975 c1526 c1575 c1590 c1593 c1938 c1631 c1640 c1646 c1895 c1687 c1842 c1743
  have c3215 := derive57_3215 z c183 c233 c2857 c3126 c3214 c244 c289 c191 c334 c148 c140 c293 c82 c345 c29 c40 c395 c446 c2846 c2792 c2840 c439 c492 c2741 c2784 c2733 c3018 c533 c593 c541 c2690 c2693 c589 c2634 c2644 c634 c645 c2583 c2594 c683 c695 c2546 c2540 c746 c739 c792 c2492 c2484 c2433 c784 c841 c2441 c2393 c833 c889 c2390 c2344 c893 c934 c983 c945 c2334 c2294 c1046 c995 c2283 c2240 c1092 c1039 c2246 c2184 c1141 c1084 c1133 c2192 c2133 c1189 c1234 c1193 c2141 c2093 c1245 c1283 c2090 c1295 c1346 c2044 c2034 c1983 c1339 c1392 c1994 c1940 c1946 c1384 c1441 c1884 c1892 c1841 c1433 c1489 c1833 c1493 c1534 c1790 c1793 c1545 c1583 c1744 c1646
  have c3216 := derive57_3216 z c334 c383
  have c3217 := derive57_3217 z c3216 c286 c281 c326 c337 c387
  have c3218 := derive57_3218 z c425 c376
  have c3219 := derive57_3219 z c3126 c97 c2846 c1646 c43 c2788 c1692 c1688 c2792 c2839 c2730 c1741 c1738 c1730 c2741 c2734 c2781 c2676 c1783 c1794 c1780 c2683 c2723 c2625 c1842 c1836 c1825 c1822 c2637 c2646 c2670 c2620 c2588 c1891 c1884 c1878 c1868 c2573 c2577 c2566 c1933 c1944 c1926 c1969 c1917 c2530 c2523 c2510 c1992 c1975 c1986 c2024 c2027 c1965 c2476 c2425 c2470 c2459 c2038 c2074 c2080 c2010 c2059 c2422 c2416 c2122 c2379 c2368 c2360 c2309 c2168 c2326 c2269
  have c3220 := derive57_3220 z c234 c183 c275 c323 c225 c2857 c241 c3126 c3084 c192 c292 c93 c341 c87 c137 c394 c35 c3211 c179 c131 c442 c218 c222 c79 c27 c491 c173 c272 c2831 c544 c123 c259 c209 c315 c592 c71 c166 c360 c3177 c641 c19 c110 c421 c465 c472 c2823 c57 c510 c518 c528 c567 c2773 c12 c559 c615 c586 c576 c627 c2810 c619 c660 c634 c2759 c674 c721 c709 c683 c694 c677 c735 c2716 c765 c2915 c732 c791 c2660 c2968 c810 c834 c844 c782 c774 c859 c883 c892 c824 c871 c830 c915 c941 c880 c960 c925 c936 c922 c1009 c984 c994 c978 c968 c1033 c1042 c1026 c1017 c1091 c1075 c1069 c1086 c1065 c1124 c1144 c1134 c1127 c3051 c1110 c1180 c1174 c1192 c1183 c1159 c1226 c1236 c1241 c1215 c1222 c1260 c1275 c1284 c1294 c1268 c1317 c1309 c1335 c1391 c1328 c1369 c1365 c1386 c1376 c1427 c1421 c1410 c1459 c1434 c1444 c1485 c1477 c1474 c1515 c1492 c1541 c1532 c1535 c1524 c1560 c1609 c1582 c1590 c1593 c1574 c1621 c1665 c1632 c1640 c1674 c1710 c1721 c1682 c1759 c1771 c1815 c1860 c1909 c3219 c302 c1648 c42 c1696 c1690 c2842 c2838 c1742 c1738 c1732 c2788 c2733 c2780 c1791 c1784 c1780 c2730 c2722 c1844 c1833 c1830 c1822 c2687 c2675 c2668 c1892 c1941 c1886 c1875 c1868 c2634 c2629 c1934 c1983 c1928 c1969 c1917 c2583 c2569 c2576 c2046 c1976 c1965 c3056 c2537 c2525 c2025 c2036 c2010 c2021 c2473 c2484 c2433 c2088 c2071 c2430 c2133 c2130 c2387 c3172 c2186
  have c3221 := derive57_3221 z c234 c3220 c3077 c245 c195
  have c3222 := derive57_3222 z c3077 c2858 c287 c234 c183 c140 c82 c92 c29 c147 c37 c2843 c3131
  have c3224 := derive57_3224 z c242 c3077 c2858 c246 c284 c239 c95 c196 c147 c150
  have c3226 := derive57_3226 z c3077 c2858 c190 c134 c144 c92
  have c3227 := derive57_3227 z c3077 c2858 c3226 c183 c140 c82 c92 c29 c147 c37 c2843 c3131
  have c3228 := derive57_3228 z c2858 c3077 c242 c3227 c246 c3224 c95 c290 c144 c240 c184
  have c3229 := derive57_3229 z c3228 c2857 c3126 c184 c133 c88 c145 c30 c40 c96 c191 c2833 c2844 c239 c2790 c2796 c2734 c295 c284 c2742 c2683 c345 c333 c2691 c2643 c2640 c396 c389 c2594 c2584 c442 c434 c2544 c2533 c491 c483 c2496 c2490 c539 c543 c2442 c2434 c2383 c584 c633 c595 c2391 c2343 c2340 c645 c696 c689 c3091 c2294 c2284 c742 c791 c783 c839 c2233 c2244 c843 c884 c2196 c2190 c895 c933 c945 c2142 c2134 c996 c989 c2091 c2083 c1042 c1034 c2043 c2040 c1984 c1091 c1083 c1994 c1933 c1139 c1143 c1944 c1896 c1890 c1184 c1233 c1195 c1842 c1834 c1245 c1296 c1791 c1783 c1289 c1342 c1743 c1740 c1334 c1694 c1684 c1383 c1633 c1644 c1443 c1596 c1542
  have c3230 := derive57_3230 z c3228 c2857 c3126 c93 c35 c191 c96 c42 c2796 c152 c296 c2846 c342 c393 c2788 c2741 c388 c444 c2734 c434 c492 c3106 c2683 c2695 c483 c593 c541 c2646 c2632 c2635 c531 c3102 c590 c2591 c2576 c2586 c576 c640 c2539 c2525 c2543 c625 c696 c690 c2496 c2489 c2482 c2426 c681 c742 c791 c737 c2442 c2436 c2386 c2375 c726 c2391 c2343 c2339 c2332 c2276 c775 c787 c2297 c2289 c2236 c2225 c831 c843 c840 c2246 c2196 c2182 c876 c890 c896 c2188 c2141 c2126 c925 c937 c942 c2134 c2095 c2075 c981 c993 c988 c2083 c2042 c2035 c2032 c1026 c1044 c1034 c1991 c2868 c1976 c1986 c1925 c1075 c1092 c1083 c1896 c1943 c1882 c1131 c1141 c1135 c1842 c1889 c1826 c1187 c3048 c1193 c1791 c1836 c1775 c1225 c1237 c1248 c1786 c1281 c1326 c1296 c1290 c1743 c1739 c1732 c1337 c1387 c1342 c1391 c1689 c1676 c1443 c1440 c1646 c1625 c1490 c1588
  have c3231 := derive57_3231 z c3229 c3228 c2857 c3126 c96 c191 c93 c240 c138 c134 c290 c188 c87 c175 c125 c35 c231 c80 c22 c276 c2825 c2836 c2782 c325 c337 c2726 c381 c2675 c426 c475 c3230 c43 c45 c346 c3065 c392 c441 c388 c434 c483 c494 c531 c546 c3105 c587 c576 c591 c643 c640 c625 c696 c690 c681 c742 c791 c737 c726 c775 c787 c831 c840 c3138
  have c3232 := derive57_3232 z c3228 c2857 c3126 c3231 c3229 c145 c139 c87 c192 c148 c94 c253 c42 c35 c2846 c2791 c188 c238 c290 c293 c175 c225 c346 c340 c132 c281 c392 c441 c74 c326 c21 c2832 c375 c387 c2838 c2776 c2725 c431 c438 c2784 c2733 c476 c484 c533 c494 c2745 c2682 c2696 c525 c581 c593 c542 c2641 c2685 c2626 c2575 c585 c626 c3024 c2636 c643 c640 c2589 c2593 c698 c690 c2546 c2532 c2539 c746 c740 c731 c2492 c2476 c2486 c2425 c792 c776 c3059 c787 c2441 c2436 c2382 c841 c837 c2389 c2393 c2326 c2275 c2336 c890 c893 c881 c2347 c2289 c2296 c2238 c946 c940 c926 c975 c2246 c2232 c2184 c992 c1041 c987 c1031 c1038 c2191 c2176 c2133 c1076 c1084 c1133 c1094 c2145 c2125 c2096 c1125 c1193 c1142 c2085 c2082 c2041 c1185 c1181 c1240 c2026 c2036 c1243 c1226 c1975 c1986 c1993 c1290 c1298 c1275 c1932 c1939 c1946 c1346 c1331 c1340 c1396 c1886 c1876 c1892 c1387 c1376 c1441 c1843 c1836 c1425 c1437 c1490 c1789 c1793 c1493 c1481 c1546 c1540 c1739 c1526 c1575 c1592 c1638
  have c3233 := derive57_3233 z c3228 c2857 c3126 c3229 c3231 c148 c192 c145 c188 c139 c87 c94 c35 c253 c2846 c42 c2791 c3232 c294 c284 c237 c342 c333 c231 c176 c391 c276 c125 c325 c80 c22 c381 c385 c2825 c2836 c2782 c426 c475 c437 c443 c2788 c2876 c487 c496 c2734 c2745 c2675 c531 c542 c538 c2683 c2692 c2641 c576 c591 c584 c633 c2875 c2632 c625 c644 c2589 c2593 c2576 c685 c681 c692 c2546 c2539 c2525 c743 c737 c726 c2492 c2488 c2482 c2426 c793 c790 c775 c2441 c2434 c2383 c2375 c848 c840 c3073 c2395 c2335 c2332 c2276 c890 c896 c876 c2342 c2286 c2293 c2236 c2225 c946 c925 c937 c2243 c2182 c991 c988 c981 c2197 c2189 c2136 c2126 c1044 c1034 c1026 c2146 c2096 c2086 c2075 c1092 c1083 c1075 c2041 c2032 c2038 c1141 c1135 c1131 c1976 c1925 c1995 c1984 c1190 c1193 c3048 c1942 c1933 c1246 c1240 c1225 c1891 c1885 c1882 c1288 c1292 c1281 c1326 c1843 c1839 c1826 c1334 c1341 c1375 c1789 c1796 c1775 c1383 c1394 c1431 c1742 c1738 c1435 c1442 c1487 c1691 c1684 c1543 c1645
  have c3234 := derive57_3234 z c434 c496 c388 c443 c542 c376 c3218 c332 c490 c591 c481 c276 c526 c537 c182 c587 c575 c126 c643 c640 c631 c73 c698 c690 c676 c28 c746 c740 c725 c2826 c2836 c792 c781 c788 c2775 c2786 c841 c826 c834 c2743 c2739 c2732 c894 c875 c883 c2689 c2696 c2676 c942 c935 c931 c2636 c2642 c2625 c991 c987 c2958 c2593 c2588 c2582 c1040 c1043 c1025 c2545 c2534 c2526 c1090 c1096 c1081 c2492 c2483 c2475 c1142 c1191 c1137 c1126 c2441 c2432 c2435 c1187 c1175 c2389 c2376 c2393 c1243 c1240 c1231 c2339 c2325 c2347 c1290 c1298 c1276 c1325 c2289 c2296 c2282 c1346 c1340 c1396 c1388 c1381 c2246 c2236 c2226 c1441 c1434 c1426 c1475 c2191 c2175 c2186 c1483 c1494 c1535 c1531 c2143 c2139 c2132 c1546 c1587 c2089 c2096 c2076 c1591 c1640 c1643 c2042 c2025 c2036 c1696 c1991 c1988 c1742 c1945 c1934 c1883 c1843
  have c3235 := derive57_3235 z c3228 c2857 c3126 c3233 c244 c191 c145 c139 c87 c148 c94 c234 c294 c352 c42 c35 c2846 c2791 c342 c391 c283 c187 c336 c3234 c440 c483 c387 c444 c331 c382 c492 c226 c230 c541 c181 c280 c131 c267 c217 c323 c79 c27 c174 c368 c417 c2838 c2831 c118 c429 c480 c473 c2784 c2733 c65 c526 c536 c518 c567 c2745 c2696 c20 c575 c584 c633 c594 c627 c623 c2641 c2818 c642 c682 c685 c668 c2778 c2767 c691 c743 c740 c732 c717 c773 c2724 c2730 c790 c796 c782 c829 c818 c2668 c2676 c2687 c842 c891 c838 c888 c867 c879 c2617 c2625 c2634 c933 c944 c923 c930 c2577 c2574 c2518 c2583 c2595 c992 c1041 c968 c986 c976 c2528 c2467 c2478 c2546 c2535 c1017 c1034 c1025 c2488 c2430 c2424 c2491 c1077 c1083 c1094 c1073 c2434 c2383 c2376 c2368 c2445 c1132 c1142 c1135 c1191 c1118 c2325 c2337 c2317 c2392 c1188 c1182 c1167 c1223 c2888 c2284 c2274 c2341 c1234 c1244 c1230 c1268 c1317 c2233 c2228 c2218 c2167 c2295 c1283 c1343 c1292 c1276 c1325 c1373 c2181 c2124 c2242 c1336 c2068 c2191 c2185 c1384 c1394 c1377 c2017 c2143 c2139 c2131 c1433 c1442 c1429 c2089 c2096 c2081 c2028 c1493 c1485 c1482 c2042 c2038 c1980 c1988 c1543 c1540 c1532 c1926 c1933 c1590 c1582 c1887 c1646 c1632 c1834 c1688 c1783
  have c3236 := derive57_3236 z c3228 c2857 c3126 c3233 c244 c191 c148 c145 c139 c87 c94 c234 c294 c352 c42 c35 c2846 c2791 c2784 c2733 c2696 c2745 c2641 c2836 c283 c3235 c384 c433 c486 c537 c532 c481 c584 c633 c342 c391 c496 c444 c541 c594 c642 c691 c335 c187 c744 c686 c740 c630 c626 c790 c796 c580 c682 c842 c891 c617 c567 c732 c673 c718 c524 c782 c767 c468 c832 c838 c823 c428 c417 c888 c868 c917 c879 c326 c374 c933 c944 c929 c275 c318 c992 c1041 c982 c985 c973 c181 c229 c1038 c1032 c1018 c131 c224 c1084 c1133 c1094 c1079 c1067 c79 c168 c1193 c1142 c1130 c1123 c2831 c117 c1186 c1176 c1168 c1217 c72 c1234 c1244 c1225 c1273 c1277 c1318 c14 c2817 c1283 c1343 c1292 c1332 c1335 c1379 c1367 c2774 c2780 c1393 c1390 c1432 c1423 c2718 c2667 c2726 c1448 c1440 c1482 c1468 c1517 c2675 c2687 c1490 c1496 c1532 c1538 c1573 c1580 c1618 c2638 c2624 c2627 c1546 c1584 c1626 c1667 c2583 c2595 c2578 c2568 c2517 c1591 c1633 c1675 c1723 c2546 c2531 c2535 c2474 c1644 c1686 c1696 c1768 c1817 c2491 c2488 c2481 c2428 c2418 c1734 c1727 c1741 c2445 c2434 c2383 c2378 c1783 c1779 c1794 c2392 c2331 c2335 c1846 c1835 c1832 c2341 c2281 c2289 c2293 c1891 c1882 c1888 c1873 c2231 c2246 c2239 c1944 c1934 c1929 c1918 c2181 c2192 c1992 c1979 c2138 c2035
  have c3237 := derive57_3237 z c378 c430 c418 c467 c523 c568 c579 c629
  have c3238 := derive57_3238 z c3233 c234 c283 c3235 c384 c433 c486 c537 c532 c481 c584 c633 c3228 c244 c294 c342 c391 c2857 c3126 c191 c148 c145 c139 c94 c352 c496 c444 c541 c594 c642 c691 c335 c87 c42 c35 c2846 c2791 c187 c2836 c2784 c2733 c2745 c2696 c2641 c3236 c792 c743 c841 c734 c685 c783 c3237 c325 c428 c226 c279 c230 c181 c218 c273 c131 c167 c318 c79 c124 c423 c2831 c66 c468 c13 c2824 c517 c2778 c2768 c573 c580 c618 c2728 c2717 c3024 c667 c2681 c2685 c2674 c723 c727 c2631 c2638 c2618 c779 c768 c2584 c2595 c2567 c2578 c2524 c835 c832 c817 c873 c2533 c2542 c2530 c2468 c2417 c893 c890 c882 c918 c2491 c2476 c2487 c2425 c2374 c946 c940 c932 c967 c2445 c2434 c2383 c2318 c992 c1041 c988 c982 c1023 c1068 c1030 c2392 c2377 c2267 c1034 c1117 c1076 c2341 c2331 c2335 c1083 c1094 c1136 c1125 c2281 c2289 c2293 c1142 c1191 c1184 c1233 c1177 c1173 c2231 c2224 c2246 c2239 c1244 c1229 c1218 c2181 c2168 c2192 c2188 c1292 c1282 c1285 c1267 c2128 c2117 c2141 c2138 c1341 c1338 c1332 c1323 c2074 c2080 c2095 c2083 c1384 c1394 c1379 c1368 c2018 c1967 c2026 c2037 c2042 c1433 c1442 c1429 c1975 c1984 c1991 c1493 c1485 c1482 c1924 c1933 c1927 c1945 c1543 c1540 c1532 c1868 c1881 c1892 c1590 c1582 c1828 c1817 c1838 c1632 c1726 c1780
  have c3239 := derive57_3239 z c131 c79 c27
  have c3240 := derive57_3240 z c226 c275
  have c3241 := derive57_3241 z c841 c3240 c229 c325 c2733 c476 c429 c378 c525 c373 c424 c268 c272 c223 c322 c173 c309 c259 c123 c365 c216 c71 c410 c160 c19 c471 c459 c109 c2823 c515 c522 c64 c2773 c2780 c560 c578 c568 c6 c2730 c609 c626 c3024 c636 c617 c2809 c2675 c2687 c665 c710 c669 c733 c2766 c2638 c721 c759 c727 c2720 c2710 c2583 c2595 c771 c782 c785 c2659 c2670 c2546 c824 c815 c832 c838 c2623 c2627 c2616 c2491 c880 c874 c860 c884 c894 c2580 c2573 c2560 c926 c975 c909 c921 c933 c942 c2537 c2526 c2520 c2509 c986 c965 c972 c991 c2484 c2433 c2475 c2891 c2466 c2410 c1034 c1044 c1010 c1028 c1018 c2445 c2396 c2429 c2418 c2359 c1083 c1092 c1059 c1076 c1067 c2341 c2376 c2387 c2367 c2316 c2319 c1141 c1119 c1115 c1160 c1136 c1125 c2325 c2334 c2270 c2260 c2209 c2277 c1194 c1174 c1209 c1221 c1184 c1233 c1177 c2283 c2295 c2223 c2166 c2231 c1242 c1291 c1230 c1265 c1272 c1310 c1318 c2246 c2235 c2173 c2110 c2120 c2059 c2181 c1276 c1286 c1325 c1359 c1367 c1378 c2188 c2070 c2016 c1334 c1344 c1385 c1419 c1415 c1426 c1475 c1436 c2134 c2130 c1960 c1392 c1471 c1484 c1533 c2083 c2080 c1909 c1441 c1527 c2025 c2037 c2022 c1494 c1582 c1979 c1984 c1968 c1542 c1926 c1933 c1917 c1591 c1585 c1887 c1875 c1869 c1640 c1632 c1834 c1823 c1682 c1780
  have c3242 := derive57_3242 z c841 c2733 c368 c472 c420 c317 c416 c460 c223 c271 c360 c509 c173 c266 c565 c123 c210 c621 c610 c71 c159 c659 c671 c19 c116 c715 c724 c727 c2823 c58 c760 c771 c782 c785 c2773 c2780 c5 c809 c821 c832 c838 c2730 c2816 c865 c880 c874 c884 c894 c2675 c2687 c2760 c910 c921 c926 c975 c933 c942 c2638 c2709 c2720 c959 c971 c986 c991 c2583 c2595 c2672 c2666 c2610 c1015 c1027 c1024 c1074 c1034 c1044 c2546 c2629 c2618 c2559 c1060 c1085 c1080 c1092 c2491 c2576 c2567 c2519 c2516 c2460 c1121 c1109 c1136 c1126 c1141 c2537 c2525 c2473 c2477 c2420 c2409 c1172 c1165 c1184 c1233 c1177 c1194 c2484 c2433 c2430 c2372 c2366 c2310 c1228 c1218 c1210 c1259 c1242 c1291 c2445 c2396 c2376 c2387 c2318 c2259 c1276 c1286 c1325 c1267 c1319 c1315 c2341 c2325 c2334 c2279 c2267 c2219 c1334 c1344 c1385 c1374 c1360 c2283 c2295 c2237 c2226 c2216 c2177 c1377 c1392 c1424 c1409 c2246 c2184 c2160 c2170 c1432 c1435 c1441 c1474 c1465 c2191 c2133 c2127 c2109 c2120 c2066 c1482 c1493 c1490 c1510 c1521 c2145 c2096 c2985 c2085 c2081 c2073 c2010 c1532 c1546 c1540 c1559 c1571 c2031 c2023 c1959 c1582 c1592 c1588 c1615 c1624 c1980 c1973 c1922 c1638 c1630 c1660 c1671 c1868 c1680 c1721 c1725 c1774
  have c3243 := derive57_3243 z c528 c841 c229 c2733 c632 c687 c3024 c579 c733 c574 c523 c3242 c367 c470 c268 c272 c321 c223 c260 c315 c173 c209 c360 c123 c166 c465 c71 c110 c510 c19 c57 c559 c615 c2823 c12 c622 c660 c2773 c2780 c2810 c668 c709 c2730 c2759 c728 c717 c765 c769 c2675 c2687 c2716 c2722 c776 c3059 c786 c810 c821 c2638 c2660 c2968 c2668 c834 c859 c871 c877 c2583 c2595 c2629 c2617 c883 c894 c915 c924 c932 c935 c2546 c2576 c2569 c2566 c946 c960 c971 c982 c2491 c2537 c2525 c2520 c2510 c991 c988 c1009 c1024 c1030 c1072 c2484 c2433 c2473 c2477 c2459 c1034 c1044 c1080 c1065 c1118 c2445 c2396 c2430 c2423 c2416 c1083 c1092 c1136 c1125 c1110 c1178 c1167 c2341 c2376 c2387 c2898 c2370 c2360 c1141 c1184 c1233 c1159 c1226 c2325 c2334 c2277 c2273 c2309 c1194 c1215 c1219 c1260 c1275 c1286 c2283 c2295 c2231 c2223 c2266 c2210 c1242 c1291 c1271 c1321 c1309 c1334 c1344 c2246 c2235 c2181 c2173 c2159 c1327 c1374 c1380 c1365 c1383 c1392 c2188 c2123 c2116 c2060 c1426 c1475 c1436 c1421 c1410 c1441 c2134 c2130 c2070 c2009 c1484 c1533 c1471 c1494 c2083 c2080 c2020 c1966 c1527 c1524 c1542 c2025 c2037 c1973 c1977 c1910 c1582 c1574 c1585 c1984 c1923 c1930 c1859 c1624 c1632 c1870 c1876 c1674 c1768 c1822
  have c3244 := derive57_3244 z c528 c3243 c626 c580 c524 c468 c417
  have c3245 := derive57_3245 z c367 c469 c268 c272 c321 c315 c3177
  have c3246 := derive57_3246 z c1122 c1118 c1070 c1010 c1066
  have c3253 := derive57_3253 z c1438 c1434 c1382 c1386
  have c3255 := derive57_3255 z c2426 c2430 c2479 c2473 c2518
  have c3256 := derive57_3256 z c2518 c2522 c2571 c2565 c2610
  have c3257 := derive57_3257 z c1069 c1167 c1272 c1268 c1220 c1216 c1160 c1109
  have c3264 := derive57_3264 z c2133 c2186 c2237 c2232 c2280 c2329 c2323
  have c3265 := derive57_3265 z c2139 c2184
  have c3266 := derive57_3266 z c3265 c2133 c3264 c2237 c2417 c2976
  have c3267 := derive57_3267 z c2866 c2134
  have c3268 := derive57_3268 z c1494 c1542 c1591
  have c3269 := derive57_3269 z c828 c824 c770 c880 c874 c710 c926 c975 c936 c766 c984 c816 c1033 c1044 c866 c1096 c916 c922 c1141 c972 c1017 c1028 c1076 c1086 c1125 c1134 c1183 c1194 c1246 c1291 c3246 c1178 c1226 c1236 c1275 c1284 c1333 c1344 c1396 c3253 c3268 c1441
  have c3270 := derive57_3270 z c1334 c1344 c1283 c1246
  have c3271 := derive57_3271 z c1288 c1236 c1276
  have c3272 := derive57_3272 z c1026 c1030 c978 c974
  have c3273 := derive57_3273 z c1393 c3270 c1346 c1339 c1292 c1193 c1183 c1288 c1236 c1232 c3048
  have c3274 := derive57_3274 z c1340 c1284
  have c3275 := derive57_3275 z c3274 c1333 c1287 c1344 c1383 c1236 c1282 c1392 c1231 c1441 c3268 c1436 c1380 c1376 c1330 c1317 c1274 c1218 c1178 c1167 c1076 c1124 c977 c1017 c1068
  have c3276 := derive57_3276 z c883 c668 c621 c570 c717 c616 c3269 c876 c827 c925 c936 c818 c988 c867 c1033 c1044 c1096 c1141 c3272 c1086 c1134 c1183 c1194 c1246 c1291 c3275 c1396 c3273 c1441 c1343 c3268 c1334 c1438 c3253 c1235 c1375 c1275 c1326
  have c3277 := derive57_3277 z c1396 c1334 c1283 c1243 c1292 c1344 c1189 c1441 c1235 c3268 c1438 c3253 c1375 c1275 c1326
  have c3278 := derive57_3278 z c1396 c3277 c1345 c1442 c1389 c1543 c1434 c1483
  have c3279 := derive57_3279 z c1492 c1496 c1545 c1539 c1584 c1633
  have c3280 := derive57_3280 z c1289 c1297 c1246 c1239 c1192 c1134 c1141 c1095
  have c3281 := derive57_3281 z c1390 c1288 c1189 c3271 c1325 c2909 c1381 c1437
  have c3282 := derive57_3282 z c3281 c1183 c1234
  have c3283 := derive57_3283 z c1393 c3278 c1339 c3280 c1292 c1343 c1241 c1442 c1543 c3282
  have c3284 := derive57_3284 z c1245 c1189 c1239
  have c3285 := derive57_3285 z c3284 c1243 c1183 c1234
  have c3286 := derive57_3286 z c1343 c1395 c1291 c3285 c1284 c1245 c1183 c1192 c1134 c1141 c1095
  have c3287 := derive57_3287 z c1384 c1433 c3286 c1346 c1441 c1545 c1489
  have c3288 := derive57_3288 z c1183 c1234
  have c3289 := derive57_3289 z c991 c1591 c3283 c3287 c1333 c3288 c1290 c1243 c1189 c3285 c1133 c1195 c1291 c1142 c1043 c1085 c1034 c935 c3275
  have c3290 := derive57_3290 z c1096 c1139
  have c3291 := derive57_3291 z c876 c880 c828 c768 c824
  have c3292 := derive57_3292 z c1184 c1243 c1287 c3290 c1142 c1043 c1033 c1086 c1138 c1126 c1175 c1231
  have c3293 := derive57_3293 z c1180 c1229 c1168 c1117 c1074 c1028 c1018 c978
  have c3294 := derive57_3294 z c1044 c1033 c1096 c1141 c1086 c1333 c1383 c3292 c1234 c1285 c1137 c1194 c1081 c1132 c1291 c1395 c1441 c3268 c1436 c3293 c1275 c1179 c1380 c1376 c1328 c1324 c1268 c1174 c1118 c1067 c1024 c1030 c968 c917 c925 c874 c828
  have c3295 := derive57_3295 z c1044 c1033 c1096 c1141 c1086 c3294 c1384 c1343 c1433 c1442 c1395 c1543 c1291 c1245 c1194 c1288 c1138 c2909 c1126 c1175 c1276
  have c3296 := derive57_3296 z c1033 c1086 c1096 c3295 c1393 c1292 c1193 c1184 c1137 c1233 c1081 c1132 c1334 c1286 c1230 c1226 c1180 c1167 c1124 c1068 c1017 c1028 c974 c926 c918 c827 c867
  have c3297 := derive57_3297 z c625 c3053 c517 c678 c726 c775 c786 c838 c883 c894 c946 c991 c3276 c667 c3289 c3291 c936 c984 c1033 c1044 c1096 c1141 c3296 c1246 c1242 c1190 c1194
  have c3298 := derive57_3298 z c1242 c1194
  have c3299 := derive57_3299 z c3298 c1191 c1244
  have c3300 := derive57_3300 z c1039 c936 c2922 c986 c786 c837 c926 c832
  have c3301 := derive57_3301 z c1096 c1137 c3299 c3300 c1086 c1034 c1081 c933 c884 c785 c3296 c825 c775 c877 c926 c678 c729 c1028 c620 c724 c560 c616 c666 c716 c766 c772 c867 c968 c972 c920 c916 c860
  have c3302 := derive57_3302 z c726 c730 c678 c674
  have c3303 := derive57_3303 z c3302 c786 c883 c936 c984 c1033 c1096 c1044 c1141 c3301 c1190
  have c3304 := derive57_3304 z c3302 c786 c883 c936 c984 c1033 c1086 c1096 c3303 c1184 c1138 c1082 c975 c1026
  have c3305 := derive57_3305 z c876 c825
  have c3306 := derive57_3306 z c3305 c775 c878 c678 c729 c620 c724 c560 c818 c822 c616 c772 c759 c716
  have c3307 := derive57_3307 z c3302 c733 c841 c894 c942 c991 c3289 c3304 c3305 c3306 c776 c880 c3291 c828 c677 c717 c824
  have c3308 := derive57_3308 z c2675 c173 c123 c368 c317 c271 c733 c625 c841 c215 c165 c115 c63 c11 c2815 c2765 c2715 c2722 c2672 c2629 c2617 c2576 c2537 c2525 c2484 c2433 c2445 c2396 c2341 c3255 c2387 c2334 c2283 c2295 c2246 c2191 c3256 c2479 c2375 c3266 c2096 c3267 c2184 c2235 c2145 c2985 c2041 c1995 c1942 c1891 c2993 c1845 c1792 c1741 c2980 c1695 c1642 c1591 c3279 c3297 c518 c471 c420 c567 c466 c3302 c786 c3307 c834
  have c3309 := derive57_3309 z c3240 c229 c583 c2733 c744 c792 c3241 c377 c475 c3244 c576 c527 c636 c3245 c368 c317 c223 c271 c173 c123 c71 c19 c2823 c2773 c2780 c2730 c2675 c2687 c2638 c2583 c2595 c2546 c2491 c3308 c265 c310 c359 c419 c415 c471
  have c3310 := derive57_3310 z c688 c684 c636 c632 c576 c525
  have c3311 := derive57_3311 z c3228 c2857 c3126 c3233 c244 c191 c148 c145 c139 c87 c94 c234 c294 c352 c42 c35 c2846 c2791 c187 c3235 c335 c3240 c181 c3239 c2838 c2784 c2733 c2696 c2745 c2641 c131 c79 c2831 c342 c391 c283 c384 c444 c433 c496 c541 c594 c642 c691 c3238 c485 c583 c3310 c3309 c279 c230 c326 c273 c427 c318 c367
  have c3312 := derive57_3312 z c3228 c2857 c3126 c3233 c244 c191 c145 c148 c234 c139 c283 c294 c94 c342 c352 c391 c3235 c384 c433 c335 c496 c3311 c534 c538 c486 c482 c426 c375
  have c3313 := derive57_3313 z c3228 c2857 c3126 c3233 c244 c191 c148 c145 c3312 c233 c140 c289 c334 c293 c82 c3216 c345 c29 c40 c2840 c395 c446 c2846 c2784 c2733 c439 c492 c2792 c2741 c2690 c2693 c3018 c533 c541 c2634 c2644 c589 c593 c2583 c2594 c634 c645 c2546 c2540 c683 c695 c739 c2492 c2484 c2433 c746 c784 c2441 c2393 c792 c833 c2390 c2344 c841 c893 c889 c2334 c2294 c934 c945 c2283 c2240 c983 c995 c2246 c2184 c1046 c1039 c2192 c2133 c1092 c1141 c1084 c1133 c2141 c2093 c1189 c1193 c2090 c3288 c1245 c2044 c2034 c1983 c1283 c1295 c1994 c1946 c1339 c1384 c1346 c1892 c1940 c1433 c1392 c1441 c1841 c1884 c1833 c1493 c1489 c1790 c1793 c1545 c1534 c1744 c1646 c1583
  have c3314 := derive57_3314 z c3313 c241 c3077 c195 c291 c433 c384 c333 c344 c238 c3222 c392 c281 c326 c435 c375
  have c3315 := derive57_3315 z c3240 c175 c132 c74 c84 c32
  have c3316 := derive57_3316 z c284 c333
  have c3317 := derive57_3317 z c3313 c241 c3077 c3227 c195 c189 c139 c291 c3316 c238 c340 c3222 c3315 c281
  have c3318 := derive57_3318 z c3313 c45 c3084 c241 c2858 c2861 c3131 c2843 c3317 c3077 c3227 c195 c189 c139 c291 c238 c334 c3315 c288 c343 c331 c390 c398 c446 c3218 c440 c488 c534
  have c3319 := derive57_3319 z c3313 c45 c3084 c241 c2858 c2861 c3131 c2843 c3227 c3077 c195 c189 c95 c3318 c237 c276 c231 c181 c131 c86 c2833 c139 c79 c291 c284 c344 c392 c441 c3317 c3146 c494 c593 c542 c280 c2792 c2741 c483 c386 c437 c3136 c330 c432 c317 c267 c373 c224 c418 c168 c479 c467 c523 c3003 c117 c530 c568 c72 c586 c576 c24 c2817 c644 c634 c625 c2828 c2774 c692 c683 c677 c673 c2785 c2781 c2728 c2718 c2667 c741 c732 c735 c718 c2738 c2678 c2624 c782 c793 c790 c767 c2684 c2695 c2568 c2517 c832 c848 c840 c823 c868 c2633 c2630 c2642 c882 c896 c890 c917 c929 c2593 c2587 c2576 c938 c942 c980 c988 c973 c2545 c2534 c2525 c991 c1026 c1075 c1044 c1033 c1018 c2492 c2483 c2477 c2474 c1092 c1141 c1086 c1067 c2441 c2431 c2435 c2418 c1138 c1123 c1168 c1127 c2389 c2381 c2393 c2367 c1183 c1194 c3298 c1179 c1217 c2339 c2331 c2347 c2324 c1291 c1232 c1235 c1282 c1273 c1318 c2289 c2296 c2281 c2268 c1288 c1329 c1367 c2246 c2231 c2238 c2217 c1334 c1383 c1344 c1379 c1423 c2191 c2188 c2180 c2174 c1392 c1441 c1435 c1432 c1468 c1517 c1479 c2133 c2145 c2126 c2075 c2118 c1490 c1493 c1529 c1573 c1618 c2096 c2041 c2087 c2038 c2067 c1546 c1540 c1588 c1582 c1629 c1995 c2024 c2027 c1592 c1634 c1679 c1942 c1978 c1641 c1694 c1735 c2992 c1935 c1834
  have c3320 := derive57_3320 z c3313 c45 c3084 c291 c241 c3227 c3318 c284 c344 c392 c441 c3077 c195 c237 c2858 c2861 c3131 c2843 c3317 c2792 c2741 c189 c139 c95 c276 c280 c231 c3146 c181 c494 c131 c542 c593 c79 c86 c2833 c3319 c484 c536 c385 c376 c3218 c329 c3147 c478 c532 c268 c323 c582 c588 c217 c368 c644 c634 c174 c473 c692 c683 c118 c518 c741 c65 c567 c26 c2818 c630 c623 c2826 c2767 c676 c668 c2775 c2787 c2724 c2727 c725 c736 c717 c2738 c2678 c2668 c784 c794 c777 c773 c2683 c2695 c2631 c2617 c833 c842 c891 c829 c818 c867 c2642 c2635 c2588 c2581 c2574 c885 c882 c923 c2591 c2534 c3121 c2528 c2518 c2467 c940 c943 c932 c968 c979 c2483 c2492 c2478 c2424 c990 c998 c1017 c1029 c2443 c2431 c2435 c2378 c2368 c1046 c1040 c1073 c1088 c1082 c2389 c2393 c2331 c2317 c1092 c1141 c1118 c1129 c1134 c2339 c2347 c2281 c2274 c1179 c1167 c1183 c1194 c3298 c2289 c2296 c2231 c2238 c2218 c2167 c1232 c1235 c1282 c1223 c1291 c2246 c2188 c2178 c2124 c2130 c1288 c1268 c2191 c2133 c2145 c2076 c2068 c2087 c1334 c1383 c1344 c1329 c1317 c2096 c2041 c2025 c2017 c1974 c2034 c1983 c1392 c1441 c1373 c1380 c1995 c1977 c1918 c1946 c1418 c1436 c1426 c1935 c1928 c1867 c1878 c2992 c1467 c1494 c3268 c1484 c1834 c1830 c1776 c1527 c1542 c1533 c1783 c1737 c1585 c1640
  have c3321 := derive57_3321 z c3313 c3320 c45 c3084 c291 c241 c3227 c3318 c284 c344 c392 c441 c3077 c195 c237 c2858 c2861 c3131 c2843 c3317 c2792 c2741 c189 c139 c95 c231 c279 c326 c3146 c181 c375 c386 c494 c131 c483 c542 c593 c79 c86 c536 c3150 c2833 c480 c476 c644 c634 c587 c428 c692 c683 c582 c468 c424 c741 c517 c368 c573 c618 c274 c629 c667 c679 c218 c723 c732 c735 c167 c768 c782 c793 c790 c124 c817 c829 c873 c848 c840 c66 c882 c918 c929 c896 c890 c13 c24 c2824 c938 c967 c979 c1023 c942 c2830 c2768 c984 c1030 c1068 c991 c2776 c2725 c2787 c2717 c1044 c1033 c1076 c1117 c2734 c2677 c2674 c1092 c1141 c1086 c1125 c2683 c2695 c2631 c2618 c1134 c1173 c2642 c2635 c2588 c2581 c2567 c1183 c1194 c3298 c1177 c1218 c2591 c2534 c3121 c2524 c2530 c2468 c1291 c1232 c1235 c1282 c1267 c1323 c2483 c2492 c2476 c2425 c2417 c1288 c1330 c1368 c2443 c2437 c2374 c1334 c1383 c1344 c1376 c1417 c2395 c2384 c2333 c2377 c2328 c1392 c1441 c1436 c1425 c1477 c1473 c2342 c2293 c2285 c2281 c1494 c3268 c1484 c1535 c1529 c1518 c2239 c2243 c2231 c1542 c1585 c1582 c1567 c1623 c2197 c2189 c2181 c1643 c1632 c1640 c1668 c2146 c2139 c2131 c1682 c1696 c1690 c1717 c2088 c1732 c1738 c1784 c1780 c2034 c1983 c1833 c1826 c1886
  have c3322 := derive57_3322 z c3313 c45 c3084 c241 c2858 c2861 c3131 c2843 c3317 c2792 c2741 c3077 c3227 c195 c189 c139 c95 c291 c3318 c284 c237 c344 c392 c441 c3320 c3321 c232 c325 c176 c381 c385 c125 c426 c475 c437 c86 c80 c538 c534 c2833 c22 c2825 c548 c596 c531 c2785 c2782 c590 c642 c576 c2736 c2726 c691 c625 c637 c2693 c2689 c2675 c688 c734 c681 c2647 c2639 c2632 c744 c783 c726 c775 c2589 c2596 c2576 c792 c831 c835 c2546 c2536 c2525 c841 c876 c925 c887 c893 c2491 c2488 c2482 c937 c981 c946 c2434 c2383 c2445 c2426 c2375 c1026 c1075 c992 c1041 c988 c2392 c2335 c2332 c1034 c2341 c2289 c2293 c2276 c2225 c1083 c1094 c1135 c2246 c2239 c2182 c2188 c1131 c1142 c1193 c2192 c2126 c2075 c2134 c2083 c1187 c1176 c1240 c2141 c2032 c1243 c1225 c1281 c2095 c2042 c1976 c1925 c1290 c1298 c1326 c2035 c1991 c3274 c1346 c1387 c1375 c1431 c2868 c1986 c1396 c1441 c1438 c1476 c1882 c1943 c1494 c3268 c1484 c1525 c1826 c1775 c1897 c1889 c1542 c1533 c1585 c1846 c1839 c1640 c1792 c1738
  have c3323 := derive57_3323 z c3313 c45 c3084 c291 c344 c392 c441 c3322 c241 c2858 c2861 c3131 c2843 c3317 c381 c385 c437 c490 c493 c540
  have c3324 := derive57_3324 z c2588 c2584 c2637 c2676 c2631
  have c3325 := derive57_3325 z c66 c117 c218 c173
  have c3326 := derive57_3326 z c2676 c2680 c2729 c2723 c2768
  have c3327 := derive57_3327 z c2768 c2772 c2822 c2809 c11 c58 c109 c165 c210 c259 c315 c322 c360 c3177 c417 c465 c469 c521
  have c3328 := derive57_3328 z c2822 c2770 c2810 c5 c63 c110 c159 c215 c260 c309 c321 c365 c418 c410 c459 c519
  have c3329 := derive57_3329 z c371 c322 c418 c365 c519 c410 c459
  have c3330 := derive57_3330 z c780 c776 c728 c724 c668
  have c3331 := derive57_3331 z c668 c672 c620 c616 c560
  have c3332 := derive57_3332 z c2618 c2622 c2671 c2665 c2710
  have c3333 := derive57_3333 z c2671 c2568 c2620 c2471 c2615 c2510 c2465 c2415 c2365 c2315 c2322 c2217 c2118 c2122 c2171 c2210 c2165
  have c3334 := derive57_3334 z c2326 c2275 c2234 c2185 c2336 c2176 c2227 c2384 c2125 c2079 c2485 c2475 c2429 c2378 c2890 c2373 c3333 c2669 c2567 c2472 c2521 c2515 c2609 c2560
  have c3336 := derive57_3336 z c2669 c2567 c2472 c2521 c2515 c2609 c2560
  have c3337 := derive57_3337 z c878 c820 c874 c760 c816 c924 c930 c866 c986 c976 c916 c1034 c1025 c966 c1083 c1094 c1022 c1142 c1078 c1191 c1136 c1292 c1184 c3299
  have c3338 := derive57_3338 z c3337 c926 c986 c975 c1034 c1083 c1094 c1142 c1191 c1292 c1244 c1184 c1188 c1136 c1132 c1076
  have c3339 := derive57_3339 z c1076 c1080 c1028 c1024
  have c3341 := derive57_3341 z c2533 c2526 c2487 c2383 c2475 c2429 c2890 c3336 c2423 c2671 c2568 c2620 c2373 c2380 c2471 c2615 c2326 c2275 c2337 c2510 c2284 c2465 c2233 c2245 c2415 c2192 c2365 c2141 c2315 c2272 c2229 c2176 c2187 c2125 c2134 c2083 c3334 c2026 c2095 c2037 c1975 c2042 c1984 c1991 c1933 c1945 c1892 c1841 c1742 c1795 c1838 c1834 c1881 c1887
  have c3343 := derive57_3343 z c2233 c2277 c2226 c2175 c2187 c2138 c2083 c2095 c2883 c2042 c2037 c1991 c1984 c1933 c1945 c1892 c1841 c1742 c1795 c1838 c1834 c1887 c1881 c1975 c1926
  have c3344 := derive57_3344 z c2037 c2026 c1984 c1975 c1933 c1945 c1892 c1841 c1742 c1795 c1838 c1834 c1881 c1887
  have c3345 := derive57_3345 z c2176 c2187 c2228 c2125 c2134 c2083 c2223 c2095 c2042 c1991 c3344 c2079 c2031 c2035 c2118 c1981 c1988 c2073 c1934 c1945 c2023 c1883 c1892 c1973 c1843 c1923 c1742 c1880 c1795 c1837
  have c3346 := derive57_3346 z c2533 c2526 c2487 c2383 c2475 c3341 c2427 c2376 c2325 c2337 c2288 c2233 c2245 c2192 c2141 c3343 c2279 c3345 c2230 c2273 c2367 c2318
  have c3347 := derive57_3347 z c1592 c1641
  have c3348 := derive57_3348 z c2427 c2376 c2325 c2288 c2226 c2230 c2279 c2273 c2367 c2318
  have c3349 := derive57_3349 z c2383 c2526 c2475 c3348 c2429 c2890 c3336 c2423 c2671 c2568 c2620 c2373 c2380 c2471 c2615 c2326 c2275 c2510 c2229 c2465 c2268 c2415 c2322 c2365
  have c3350 := derive57_3350 z c1887 c1836 c1784 c1929 c1831 c1687 c1726 c1730 c1780 c1767 c1823 c1868
  have c3351 := derive57_3351 z c2533 c2526 c2487 c3349 c2383 c2475 c2429 c2890 c2423 c2380 c2326 c2275 c2337 c2176 c2284 c2125 c2233 c2245 c2187 c2192 c2134 c2083 c3334 c2141 c2095 c2037 c2026 c2042 c1984 c1975 c1991 c1933 c1945 c1892 c1793 c3350 c1885 c1783 c1876 c1737 c1688 c1825 c1731
  have c3352 := derive57_3352 z c1885 c1783 c1737 c1688 c1731 c1825 c1776
  have c3353 := derive57_3353 z c2083 c2037 c1984 c1933 c1945 c1892 c1793 c3352 c1887 c1836 c1882 c3350 c1979 c2026 c1930 c1973 c2127 c2018 c2067
  have c3354 := derive57_3354 z c1878 c1930 c1918 c1967 c2023 c2068 c2079 c2129
  have c3355 := derive57_3355 z c1846 c1943 c1892 c1934 c1986 c1793 c1981 c2032 c1835 c1784 c1687 c3354 c1928 c1825 c1726 c1730 c1779 c1773 c1818 c1923 c1968 c2017 c2073 c2080 c2118 c2175 c2167 c2279 c2223
  have c3356 := derive57_3356 z c1794 c1833 c1897 c1934 c1943
  have c3357 := derive57_3357 z c2533 c2526 c2487 c3349 c3346 c2383 c2475 c45 c1391 c1442 c1491 c3347 c3188 c1598 c1645 c1692 c1584 c1640 c1741 c3351 c2376 c2325 c2337 c2288 c2233 c2245 c2187 c2192 c2134 c2083 c2141 c2095 c2042 c1991 c3353 c2035 c3355 c3356 c1734 c1790
  have c3358 := derive57_3358 z c45 c1846 c1840 c1892 c1934 c1941 c1993 c1938 c1888 c2048 c2040 c1925 c2096 c1981 c2026 c2142 c2125 c2243 c2176 c2138 c2225 c2233 c2337 c2281
  have c3359 := derive57_3359 z c45 c1741 c1793 c3358 c1834 c1845 c1883 c1898 c1939
  have c3362 := derive57_3362 z c2093 c2090 c2192 c2146
  have c3363 := derive57_3363 z c2176 c2883 c2277
  have c3364 := derive57_3364 z c2533 c2526 c2487 c2383 c2041 c1943 c1986 c3362 c2037 c2084 c2094 c2032 c2133 c2186 c2142 c2234 c2335 c3334 c2427 c2325 c3363 c2175 c2079 c2279 c2228 c2274 c2223 c2118 c2122 c2172 c2159 c2215 c2260 c2321 c2309 c2418 c2365 c2519 c2410 c2459
  have c3365 := derive57_3365 z c2284 c2288 c2337 c2276 c2225
  have c3366 := derive57_3366 z c2526 c2475 c2376 c2380 c2429 c2423 c2890
  have c3368 := derive57_3368 z c1885 c1825 c1783 c3352 c1737 c1645 c1634 c1686 c1681 c1779 c1592 c1583 c1773 c1541 c1723 c1495 c1673 c1537 c1623 c1580
  have c3370 := derive57_3370 z c1691 c1735 c1684 c1726 c1675 c1645 c1633 c1592 c1541 c1447 c1495 c1394 c1434 c1490 c1538 c1587 c1581
  have c3371 := derive57_3371 z c1691 c1783 c1885 c1927 c1876 c1825 c3370 c1737 c3368 c1779 c1867 c1818
  have c3373 := derive57_3373 z c2025 c2129 c2077 c2067 c1972 c1968 c2021 c1923 c1960 c1873 c1909 c1823 c1866 c1810 c1780 c1773 c1759 c1675 c1722 c1580 c1668 c1617
  have c3374 := derive57_3374 z c1873 c1823 c1780 c1773 c1675 c1580 c1576 c1629 c1668 c1623
  have c3375 := derive57_3375 z c1930 c2025 c3373 c3374 c1923 c1968 c2017 c2073
  have c3376 := derive57_3376 z c1741 c1794 c1842 c1943 c1691 c1836 c1784 c1887 c1831 c1882 c1733 c3353 c1645 c1634 c1685 c1592 c1583 c1541 c1495 c1537 c3375 c1929 c2026 c1979 c2127 c1973 c2018 c2067
  have c3377 := derive57_3377 z c1741 c1794 c1842 c1885 c1783 c1691 c3371 c1876 c1979 c1928 c1825 c1923 c3370 c1737 c3368 c1779 c1818
  have c3378 := derive57_3378 z c1780 c1776 c1829 c1823 c1868
  have c3379 := derive57_3379 z c1691 c1737 c1684 c3370 c1645 c1633 c1725 c1592 c1541 c1447 c1495 c1394 c1434 c1490 c1538 c1587 c1581 c1626
  have c3380 := derive57_3380 z c1741 c1991 c2083 c45 c1794 c1842 c3364 c1943 c2035 c1933 c3376 c1783 c1885 c3377 c1875 c1977 c3379 c1780 c1776 c3378 c1829 c1917 c1823
  have c3381 := derive57_3381 z c2291 c3357 c2533 c2526 c2487 c2383 c3349 c3365 c2245 c2192 c2141 c3366 c2337 c2233 c2187 c2134 c2095 c2042 c1991 c2083 c3346 c3380 c3359 c1793 c1984 c1892 c1945
  have c3382 := derive57_3382 z c1747 c1792 c1841 c1897
  have c3384 := derive57_3384 z c717 c767 c620 c671 c3338 c666
  have c3386 := derive57_3386 z c926 c930 c878 c818 c874
  have c3387 := derive57_3387 z c3384 c3386 c986 c1034 c1083 c1094 c1142 c1191 c1292 c1244 c1184 c1188 c1136 c1132 c1076 c1025
  have c3388 := derive57_3388 z c2625 c2533 c218 c2441 c45 c470 c3177 c459 c567 c315 c265 c215 c165 c115 c63 c2815 c3330 c836 c884 c933 c944 c992 c1041 c3331 c728 c3059 c3332 c2579 c2526 c2475 c2487 c2438 c2395 c2342 c2291 c2383 c3346 c3349 c3365 c2245 c2192 c2141 c3366 c2337 c2233 c2187 c2134 c2095 c2042 c1991 c3382 c3381 c3387
  have c3389 := derive57_3389 z c3388 c469 c465 c521
  have c3390 := derive57_3390 z c826 c3387 c727
  have c3391 := derive57_3391 z c783 c521 c466 c567 c509 c3330 c836 c884 c933 c944 c992 c1041 c3390 c3059 c728 c668 c672 c620 c616
  have c3392 := derive57_3392 z c875 c3059 c728 c779 c670 c774 c610 c666 c716 c766 c816 c872 c928 c986 c2958 c1034 c1025 c1083 c1094 c1142 c1191 c1292 c1244 c1184 c1188 c1136 c1132
  have c3393 := derive57_3393 z c986 c1034 c1083 c1094 c1142 c1191 c1292 c1244 c1184 c1188 c1136 c1132 c1076 c1025
  have c3394 := derive57_3394 z c891 c998 c1041 c943 c934 c835 c3392 c826 c727 c718 c767 c3393 c926 c930 c878 c874
  have c3395 := derive57_3395 z c891 c783 c3394 c992 c944 c888 c939 c3059 c836 c832
  have c3396 := derive57_3396 z c884 c940
  have c3397 := derive57_3397 z c2533 c218 c2441 c2775 c891 c783 c525 c3322 c45 c3024 c577 c3327 c2729 c2625 c3328 c2820 c2717 c3329 c321 c417 c3389 c360 c315 c265 c215 c165 c115 c63 c2815 c3332 c2579 c2526 c2475 c2487 c2438 c2383 c2395 c3366 c2342 c2337 c2291 c3349 c2284 c2233 c3346 c2245 c2187 c2192 c2134 c2141 c2095 c2042 c1991 c3382 c3381 c3391 c460 c469 c568 c516 c617 c3395 c3396 c933 c887 c836 c831 c780 c728 c724
  have c3398 := derive57_3398 z c725 c3396 c933 c887 c944 c983 c836 c882 c992 c1041 c778 c718 c774 c722 c672 c824 c709 c874 c765 c924 c930 c810 c980 c859 c1025 c1036 c915 c1084 c1133 c1094 c960 c971 c1193 c1142 c1021 c1292 c1074 c1244 c1130 c1186
  have c3399 := derive57_3399 z c891 c934 c944 c835 c992 c1041 c826 c3393 c875 c985 c928 c982 c1032 c1038 c1084 c1133 c1094 c1193 c1142 c1292 c1244 c1186 c1126 c1130 c1080 c1067 c1024 c968
  have c3400 := derive57_3400 z c725 c891 c3398 c3399 c888 c939 c832 c836
  have c3401 := derive57_3401 z c888 c939 c832 c836
  have c3402 := derive57_3402 z c817 c868
  have c3403 := derive57_3403 z c1175 c3402 c2533 c45 c768 c872 c820 c671 c860 c816 c909 c965 c760 c1010 c1059 c666 c1122 c1115 c1160 c610 c1168 c1209 c559 c1228 c1217 c1269 c522 c1276 c1265 c417 c1336 c1325 c1321 c1310 c1359 c371 c322 c1394 c1384 c1374 c1377 c1415 c310 c259 c1442 c1433 c1430 c1424 c1471 c1460 c216 c1491 c1486 c1476 c1527 c1509 c1521 c160 c1544 c1534 c1585 c1565 c1577 c1574 c109 c1592 c3347 c1621 c1610 c1635 c1632 c64 c1674 c1659 c1693 c1690 c1682 c6 c1724 c1715 c1748 c1740 c1732 c2809 c2820 c1774 c1760 c1809 c1796 c1790 c1782 c2766 c2772 c2718 c1824 c1865 c1842 c1838 c1832 c2710 c2659 c2729 c2667 c1880 c1874 c1910 c1921 c1891 c1884 c2619 c2616 c2625 c1926 c1971 c1933 c2577 c2573 c2560 c2509 c1975 c1986 c1996 c2530 c2523 c2472 c2038 c2024 c2083 c2487 c2476 c2418 c2080 c2434 c2383 c2425 c2136 c2379 c2184 c2233 c2337
  have c3404 := derive57_3404 z c672 c721 c660 c609 c566 c510 c520 c470
  have c3405 := derive57_3405 z c615 c565 c522 c515 c417 c371 c322 c365 c410
  have c3406 := derive57_3406 z c3400 c725 c891 c45 c3401 c934 c944 c835 c992 c1041 c777 c826 c875 c3404 c671 c767 c3405 c665 c710 c759 c815 c819 c871 c924 c927 c974 c985 c982 c1024 c1032 c1038 c1080 c1074 c1084 c1133 c1094 c1126 c1193 c1186 c1298 c3285 c1341 c1283 c3403
  have c3407 := derive57_3407 z c3313 c891 c783 c525 c45 c3084 c241 c2858 c2861 c3131 c2843 c3227 c3077 c195 c189 c95 c131 c86 c2833 c139 c79 c2792 c2741 c24 c2826 c2775 c2787 c2738 c2683 c2695 c2642 c2591 c3324 c3121 c2492 c2441 c3325 c72 c19 c124 c218 c274 c3326 c2637 c2533 c3397 c578 c676 c629 c725 c624 c573 c3400 c3406 c3396 c933 c887 c944 c983 c836 c882 c992 c1041 c778 c718 c774 c722 c672 c824 c659 c709 c874 c924 c616 c765 c930 c980 c560 c810 c1025 c1036 c520 c509 c859 c1084 c1133 c1094 c418 c466 c915 c1193 c1142 c321 c410 c960 c971 c1298 c3285 c316 c1009 c1021 c1341 c1243 c1283 c260 c1077 c1074 c1065 c1185 c209 c1176 c1124 c1110 c166 c1225 c1171 c1159 c110 c1215 c1222 c1260 c57 c1268 c1278 c1309 c12 c2810 c1317 c1336 c1326 c1365 c1369 c2820 c2759 c1377 c1394 c1384 c1421 c1410 c1427 c1474 c2770 c2716 c2660 c2968 c1435 c1442 c1459 c1485 c1482 c1532 c1524 c2727 c2723 c2670 c1493 c1515 c1543 c1540 c1582 c1574 c2626 c2620 c1560 c1598 c1590 c1632 c1624 c2575 c2572 c2566 c1609 c1646 c1640 c1688 c1682 c1674 c2518 c2529 c2510 c1665 c1730 c1724 c2467 c2487 c3119 c2459 c1710 c1776 c2427 c2434 c2383 c2419 c2416 c2360 c1759 c1825 c2395 c2373 c2377 c2320 c2309 c1822 c2342 c2335 c2331 c2273 c2266 c1878 c2288 c2281 c2223 c2210 c1926 c2230 c2176 c2159 c1975 c2125 c2079 c2122
  have c3408 := derive57_3408 z c223 c173 c123 c71
  have c3409 := derive57_3409 z c318 c367
  have c3410 := derive57_3410 z c3322 c633 c686 c734 c794 c842 c3407
  have c3411 := derive57_3411 z c3313 c45 c3084 c291 c241 c3227 c3077 c195 c238 c284 c344 c392 c441 c2858 c2861 c3131 c2843 c3317 c3323 c375 c438 c494 c542 c3322 c386 c483 c584 c591 c644 c692 c741 c189 c95 c325 c231 c181 c131 c86 c535 c279 c427 c525 c3409 c273 c3408 c26 c3410 c630 c626 c578 c574 c518 c467
  have c3412 := derive57_3412 z c3313 c45 c3084 c291 c241 c3227 c3077 c195 c238 c284 c344 c392 c441 c3322 c2858 c2861 c3131 c2843 c3317 c2792 c2741 c189 c139 c95 c3323 c375 c386 c325 c438 c483 c231 c279 c494 c535 c584 c181 c542 c633 c131 c591 c79 c86 c644 c2833 c692 c741 c3411 c428 c526 c479 c474 c575 c423 c318 c322 c273 c372 c359 c223 c3408 c309 c415 c173 c26 c3325 c266 c460 c2826 c19 c210 c521 c509 c2775 c2787 c159 c572 c565 c2738 c116 c628 c618 c610 c659 c2683 c2695 c3326 c58 c686 c676 c667 c715 c719 c2642 c2637 c5 c2816 c734 c725 c771 c760 c777 c2591 c3324 c2533 c2822 c2760 c783 c794 c824 c809 c865 c835 c832 c3121 c2768 c2717 c2709 c2666 c842 c891 c874 c910 c921 c888 c882 c2492 c2729 c2669 c2610 c930 c959 c971 c934 c944 c983 c2441 c2625 c2620 c2570 c2559 c976 c1022 c1015 c992 c1041 c2577 c2530 c2523 c2516 c2460 c1025 c1036 c1078 c1068 c1060 c2487 c2476 c2470 c2420 c2409 c1084 c1133 c1094 c1126 c1175 c1117 c1109 c2434 c2383 c2425 c2373 c2377 c2366 c1193 c1142 c1186 c1169 c1165 c2395 c2323 c2335 c2331 c2310 c3288 c1244 c1227 c1224 c1210 c2342 c2273 c2288 c2281 c2259 c1283 c3116 c1292 c1341 c1274 c1259 c2223 c2230 c2234 c2176 c2216 c1336 c1326 c1322 c1315 c1360 c2183 c2125 c2137 c2170 c2160 c1394 c1384 c1375 c1368 c1409 c2084 c2120 c2109 c1442 c1433 c1428 c1417 c1469 c1465 c2077 c2073 c2066 c1491 c1486 c1476 c1527 c1521 c2030 c2023 c2010 c1959 c1544 c1534 c1585 c1577 c1976 c1922 c1592 c3347 c1635 c1632 c1925 c1879 c1690 c1682 c1826 c1732
  have c3413 := derive57_3413 z c3313 c3322 c45 c3084 c241 c2858 c2861 c3131 c2843 c3317 c3077 c195 c3227 c291 c238 c284 c344 c392 c441 c3412 c276 c3146 c533 c494 c535 c484 c385 c376 c3142
  have c3414 := derive57_3414 z c3313 c45 c3084 c241 c291 c2858 c3077 c3227 c2861 c195 c3131 c189 c139 c2843 c2792 c2741 c3317 c3322 c3413 c237 c3315 c334 c281 c343 c225 c331 c390 c398 c446 c182 c376 c3218 c440 c496 c126 c488 c481 c526 c541 c73 c84 c583 c575 c594 c28 c2834 c646 c635 c631 c2826 c2783 c691 c687 c676 c2775 c2732 c743 c740 c725 c781 c2735 c2676 c2686 c2625 c790 c796 c837 c826 c2693 c2636 c2582 c842 c891 c887 c875 c2647 c2589 c2596 c2536 c2526 c2475 c940 c943 c931 c2546 c2486 c2432 c998 c990 c2958 c2491 c2443 c2439 c2386 c2376 c2325 c1046 c1040 c1025 c2396 c2336 c1092 c1141 c1081 c1088 c2342 c2293 c2282 c1126 c1175 c1134 c2288 c2226 c2175 c1183 c1194 c3298 c2245 c2234 c1231 c1235 c1291 c2192 c2183 c2135 c1287 c1276 c2141 c2089 c2132 c2093 c1343 c3274 c1325 c1381 c2076 c2025 c2039 c2047 c1396 c1390 c1437 c1426 c1982 c1996 c1989 c1442 c3282 c1493 c1475 c1531 c1926 c1936 c1942 c1543 c1540 c1576 c1886 c1875 c1891 c1590 c1625 c1832 c1839 c1646 c1688 c1786
  have c3415 := derive57_3415 z c3313 c3414 c46 c243 c3077 c526 c575 c237 c196 c3222 c291 c343 c340 c396 c437 c442 c493 c488 c544 c534 c583 c592 c643 c631 c635 c690 c676 c693 c740 c725 c781 c3068 c790 c837 c826 c3138
  have c3416 := derive57_3416 z c3313 c3414 c46 c243 c3077 c3415 c195 c236 c292 c284 c3316 c341 c389
  have c3417 := derive57_3417 z c2634 c2638 c2687 c2726 c2681
  have c3418 := derive57_3418 z c2733 c2636 c2685 c2675 c2728 c2780 c2768 c2817 c19 c66 c3325 c173 c267
  have c3419 := derive57_3419 z c2780 c2676 c2730 c2767 c2823 c14 c65 c123
  have c3420 := derive57_3420 z c2824 c13 c71 c118
  have c3421 := derive57_3421 z c260 c309 c365 c369 c421
  have c3422 := derive57_3422 z c3313 c3227 c2857 c3126 c185 c241 c192 c93 c87 c42 c2842 c2791 c3414 c46 c2864 c2692 c2641 c2743 c35 c137 c131 c79 c3239 c2831 c2838 c2733 c3417 c2595 c2542 c2491 c2445 c2392 c2341 c292 c2387 c2334 c2283 c2295 c2242 c2882 c2191 c2143 c2092 c3266 c2041 c3267 c2235 c3044 c2985 c1995 c1942 c1891 c2993 c1845
  have c3423 := derive57_3423 z c3313 c3227 c185 c2857 c3126 c241 c192 c93 c137 c131 c87 c3239 c35 c79 c2831 c42 c2842 c3414 c46 c2864 c2743 c2838 c2791 c2692 c2733 c3417 c3418 c3419 c2778 c3420 c2818 c20 c72 c174 c2773 c2726 c2687 c2583 c221 c317 c3421 c215 c165 c115 c63 c11 c2815 c2765 c2715 c2722 c2672 c2629 c2617 c2576 c3256 c2537 c2525 c2479 c2484 c2426 c2375 c3422 c2433
  have c3424 := derive57_3424 z c3313 c3227 c2857 c3126 c225 c185 c241 c192 c93 c87 c42 c2842 c3414 c46 c2864 c2743 c2791 c2692 c35 c292 c575 c233 c137 c3212 c286 c3015 c179 c131 c3239 c3068 c327 c436 c79 c2838 c2831 c791 c3018 c477 c2733 c533 c586 c634 c683 c3045 c2915 c736 c833 c844 c892 c2942 c2940 c885 c3417 c3418 c3419 c2778 c3420 c2818 c20 c72 c174 c3423 c222 c318 c271 c419 c265 c310 c359
  have c3425 := derive57_3425 z c3313 c225 c3414 c46 c526 c3416 c3227 c185 c2857 c241 c3126 c192 c93 c87 c35 c42 c2842 c2864 c2743 c3424 c182 c126 c73 c28 c2836 c2826 c2786
  have c3426 := derive57_3426 z c222 c318 c271 c420 c265 c310 c415 c460 c509 c572 c565 c667 c610 c659 c715 c719 c771
  have c3427 := derive57_3427 z c422 c370 c410 c459 c515 c571 c560 c621
  have c3428 := derive57_3428 z c3313 c2857 c3126 c93 c185 c137 c179 c131 c87 c3239 c35 c79 c2831 c42 c2838 c2784 c3414 c46 c2864 c2842 c2791 c2692 c2733 c3417 c3418 c3419 c2778 c3420 c2818 c20 c72 c174 c2773 c2726 c2687 c2583 c2641 c2595 c2542 c2491 c341 c222 c271 c210 c159 c116 c58 c5 c2816 c2760 c2709 c2720 c2666 c2672 c2610 c2629 c2618 c2567 c2559 c2576 c2519 c2537 c2525 c2473 c2477 c2484 c2433 c2445 c2430 c2392 c2387 c2341 c2334 c2295 c2283 c2242 c2882 c2191 c2143 c2092 c2900
  have c3429 := derive57_3429 z c2583 c3414 c3068 c791 c741 c481 c533 c478 c46 c529 c576 c586 c473 c524 c625 c683 c2915 c844 c892 c941 c2916 c3427 c216 c3052 c677 c622 c160 c674 c572 c732 c3050 c609 c109 c724 c782 c834 c665 c64 c774 c824 c883 c710 c6 c830 c880 c936 c984 c759 c2809 c925 c994 c1033 c815 c2766 c1042 c1093 c860 c871 c2720 c2710 c2659 c909 c921 c965 c3272 c2670 c2616 c977 c974 c1010 c1059 c1021 c1086 c2627 c2623 c2570 c2560 c2509 c1076 c1122 c1071 c3051 c1144 c1134 c3049 c2580 c2520 c2466 c1125 c1168 c1115 c1192 c1183 c1236 c1226 c2537 c2526 c2475 c2891 c2410 c2359 c1217 c1160 c1241 c1284 c1294 c1275 c2484 c2433 c2429 c2418 c1209 c1333 c1391 c2445 c2387 c2376 c2367 c1269 c1265 c2392 c2334 c2325 c2319 c2316 c1327 c1324 c1310 c1359 c2341 c2283 c2277 c2273 c2260 c2209 c1385 c1382 c1374 c1415 c2295 c2235 c2231 c2223 c2166 c1443 c1440 c1432 c1424 c1474 c1460 c2242 c2866 c2181 c2173 c2110 c2059 c1498 c1490 c1482 c1532 c1524 c1509 c2130 c2120 c2070 c2016 c1960 c1546 c1540 c1588 c1582 c1574 c1565 c2076 c2025 c1909 c1630 c1624 c1610 c2022 c1676 c1659 c1671 c1979 c1968 c1722 c1926 c1869 c1768
  have c3430 := derive57_3430 z c3313 c276 c225 c3414 c46 c376 c3218 c3425 c481 c437 c484 c3314 c384 c533 c292 c333 c327 c341 c3222 c287 c394 c2857 c192 c185 c234 c442 c3126 c93 c137 c3212 c491 c87 c179 c131 c3239 c544 c35 c42 c79 c2838 c2831 c592 c2842 c2864 c2784 c2733 c2913 c2791 c2692 c2641 c3417 c2595 c3418 c2542 c3419 c2491 c2726 c2778 c2687 c3420 c2818 c2773 c20 c72 c174 c3428 c221 c317 c3429 c2914 c585
  have c3431 := derive57_3431 z c3313 c3414 c46 c3227 c283 c3212 c241 c334 c3068 c292 c341 c394 c442 c435 c491 c488 c482 c544 c534 c529 c579 c592 c635 c693
  have c3432 := derive57_3432 z c3313 c3414 c46 c3431 c243 c287 c3077 c3316 c195 c389 c292 c341
  have c3433 := derive57_3433 z c287 c237
  have c3434 := derive57_3434 z c3433 c283 c234
  have c3435 := derive57_3435 z c276 c3430 c331 c3434 c328 c380 c432 c368 c417 c473 c518 c3432
  have c3436 := derive57_3436 z c3313 c3430 c328 c331 c276 c283 c334 c3435 c426 c379 c436 c475 c374 c484 c533 c3221
  have c3437 := derive57_3437 z c3313 c276 c3414 c46 c3430 c331 c3434 c3436 c243 c287 c3077 c3316 c195 c389 c292 c341
  have c3438 := derive57_3438 z c3313 c3437 c276 c3414 c46 c331 c3216 c383 c3434 c385 c283 c382 c434 c344 c243 c184 c483 c393 c2858 c3077 c133 c144 c445 c38 c88 c495 c546 c2841 c30 c2833 c539 c592 c3150 c2790 c2793 c2734 c641 c633 c689 c3091 c2744 c2683 c2694 c693 c783 c2640 c2646 c2584 c3068 c846 c2592 c2533 c795 c892 c2541 c2493 c2490 c839 c941 c2434 c2383 c2444 c884 c2394 c2346 c933 c989 c2340 c2292 c993 c1045 c1034 c2284 c2233 c2241 c1083 c1095 c2190 c2193 c2134 c1146 c3290 c2083 c2144 c2094 c1192 c1184 c1233 c2046 c2040 c1241 c1289 c1293 c1992 c1984 c1334 c1383 c1348 c1941 c1933 c1890 c1395 c1446 c1439 c1893 c1844 c1834 c1783 c1492 c1484 c1746 c1541 c1533 c1648 c1593
  have c3439 := derive57_3439 z c3313 c3414 c46 c3216 c383 c3434 c283 c434 c243 c184 c483 c2858 c3077 c133 c144 c195 c38 c88 c292 c2841 c30 c2833 c341 c393 c2790 c2793 c2734 c445 c2744 c2683 c2694 c495 c546 c2640 c2646 c2584 c539 c592 c2592 c2533 c584 c641 c2541 c2493 c2490 c633 c689 c3091 c2434 c2383 c2444 c693 c783 c2394 c2346 c3068 c846 c2340 c2292 c795 c892 c2284 c2233 c2241 c839 c941 c2190 c2193 c2134 c884 c2083 c2144 c2094 c933 c989 c2046 c2040 c993 c1045 c1034 c1992 c1984 c1083 c1095 c1941 c1933 c1890 c1146 c3290 c1893 c1844 c1834 c1783 c1192 c1184 c1233 c1797 c1746 c1740 c1241 c1289 c1293 c1692 c1684 c1334 c1383 c1348 c1633 c1395 c1446 c1593 c1492
  have c3440 := derive57_3440 z c3313 c284 c335 c3227 c292 c241
  have c3441 := derive57_3441 z c3313 c3414 c46 c276 c3437 c3438 c3439 c387 c3440 c286 c340 c243 c236 c291 c3077 c196
  have c3442 := derive57_3442 z c3313 c3227 c2857 c3126 c241 c192 c93 c226 c281 c175 c233 c138
  have c3443 := derive57_3443 z c3313 c3227 c2857 c3126 c241 c192 c93 c134 c3205 c187
  have c3444 := derive57_3444 z c3313 c3441 c3414 c46 c288 c343 c332 c3227 c2857 c241 c192 c3126 c292 c93 c3442 c3443 c233 c183 c338 c87 c137 c384 c433 c394 c35 c42 c180 c176 c131 c442 c493 c2842 c2864 c230 c3239 c79 c2791 c2692 c2743 c2641 c217 c167 c2838 c2831 c273 c124 c2733 c318 c3409 c66 c13 c3417 c379 c430 c423 c2824 c2768 c2595 c486 c476 c468 c2778 c2728 c2717 c2542 c534 c544 c525 c517 c2685 c2681 c2674 c2491 c583 c592 c577 c573 c2584 c2631 c2618 c2567 c643 c635 c632 c618 c667 c2533 c2578 c2530 c2524 c693 c690 c682 c723 c2487 c2476 c2468 c3068 c740 c732 c779 c768 c2434 c2383 c2445 c2425 c2417 c790 c796 c838 c832 c817 c2343 c2392 c2374 c2377 c846 c891 c884 c880 c873 c2318 c2267 c2335 c2331 c933 c944 c926 c918 c2278 c2224 c2289 c2293 c996 c1041 c3203 c986 c975 c3393 c967 c1023 c2231 c2178 c2168 c2117 c2239 c2247 c1034 c1027 c1079 c1068 c2128 c2196 c2189 c1083 c1094 c1132 c1135 c3194 c1117 c1173 c2074 c2142 c2138 c1146 c1182 c1283 c1218 c1229 c2018 c1967 c2091 c2088 c2080 c1191 c1267 c1279 c2033 c2045 c2026 c1244 c1335 c1332 c1323 c1996 c1975 c1987 c1927 c1341 c1393 c1390 c1382 c1368 c1941 c1938 c1924 c1446 c1440 c1432 c1417 c1883 c1895 c1878 c1492 c1488 c1482 c1473 c1846 c1835 c1831 c1541 c1534 c1529 c1518 c1788 c1594 c1579 c1734 c1635
  have c3445 := derive57_3445 z c3077 c239 c195
  have c3446 := derive57_3446 z c3313 c3414 c46 c243 c3077 c3445 c238 c196
  have c3447 := derive57_3447 z c3313 c3414 c46 c3441 c3444 c285 c243 c2858 c3077 c147 c92 c231 c181 c134 c131 c79 c34 c3446 c3316 c240 c291 c396 c3146 c87 c38 c3239 c2838 c280 c386 c3136 c330 c2828 c267 c3135 c224 c168 c2780 c117 c2817 c72
  have c3448 := derive57_3448 z c3313 c3441 c3444 c285 c3446 c231 c3414 c46 c243 c2858 c3077 c147 c38 c2841 c92 c134 c240 c181 c87 c291 c131 c3239 c344 c79 c2838 c34 c2795 c2783 c2742 c2691 c3447 c385 c3147 c2828 c3135 c2731 c2735 c2688 c2645 c2592 c2541 c3133
  have c3449 := derive57_3449 z c3313 c3414 c46 c3441 c3444 c285 c243 c2858 c3077 c147 c38 c2841 c92 c3446 c3316 c3448 c184 c195 c88 c292 c30 c2833 c341 c393 c2790 c2793 c2734 c389 c445 c2744 c2683 c2694 c434 c483 c495 c2640 c2646 c2584 c546 c539 c2592 c2533 c592 c584 c2541 c2493 c2490 c641 c633 c689 c3091 c2434 c2383 c2444 c693 c783 c2394 c2346 c3068 c846 c2340 c2292 c795 c892 c2284 c2233 c2241 c839 c941 c2190 c2193 c884 c2144 c2134 c933 c989 c2097 c2083 c993 c1045 c1034 c2040 c2046 c1083 c1095 c1984 c1992 c1146 c3290 c1933 c1941 c1192 c1184 c1233 c1893 c1890 c1241 c1293 c1289 c1844 c1834 c1783 c1348 c1334 c1383 c1797 c1746 c1740 c1395 c1446 c1692 c1684 c1492 c1593 c1633
  have c3450 := derive57_3450 z c3313 c3414 c46 c3441 c3444 c285 c243 c2858 c3077 c147 c92 c38 c2841 c3449 c281 c237 c3316 c184 c195 c88 c292 c30 c2833 c341 c393 c2790 c2793 c2734 c389 c445 c2744 c2683 c2694 c434 c483 c495 c2640 c2646 c2584 c546 c539 c2592 c2533 c592 c584 c2541 c2493 c2490 c641 c633 c689 c3091 c2434 c2383 c2444 c693 c783 c2394 c2346 c3068 c846 c2340 c2292 c795 c892 c2284 c2233 c2241 c839 c941 c2190 c2193 c884 c2144 c2134 c933 c989 c2097 c2083 c993 c1045 c1034 c2040 c2046 c1083 c1095 c1984 c1992 c1146 c3290 c1933 c1941 c1192 c1184 c1233 c1893 c1890 c1241 c1293 c1289 c1844 c1834 c1783 c1348 c1334 c1383 c1797 c1746 c1740 c1395 c1446 c1692 c1684 c1492 c1593 c1633
  have c3451 := derive57_3451 z c3313 c3414 c46 c283 c243 c2858 c3077 c147 c38 c2841 c92 c3316 c184 c195 c88 c292 c30 c2833 c341 c393 c2790 c2793 c2734 c389 c445 c2744 c2683 c2694 c434 c483 c495 c2640 c2646 c2584 c546 c539 c2592 c2533 c592 c584 c2541 c2493 c2490 c641 c633 c689 c3091 c2434 c2383 c2444 c693 c783 c2394 c2346 c3068 c846 c2340 c2292 c795 c892 c2284 c2233 c2241 c839 c941 c2190 c2193 c884 c2144 c2134 c933 c989 c2097 c2083 c993 c1045 c1034 c2040 c2046 c1083 c1095 c1984 c1992 c1146 c3290 c1933 c1941 c1192 c1184 c1233 c1893 c1890 c1241 c1293 c1289 c1844 c1834 c1783 c1348 c1334 c1383 c1797 c1746 c1740 c1395 c1446 c1692 c1684 c1492 c1593 c1633
  have c3452 := derive57_3452 z c2534 c2538 c2587 c2626 c2581
  have c3453 := derive57_3453 z c318 c3409 c427 c423 c479
  have c3454 := derive57_3454 z c3450 c375 c325 c279 c535 c3453 c483 c3150 c633 c591 c644 c692 c741 c3414 c46 c428 c526 c479 c368 c372 c575 c474 c322 c359 c415 c460 c521 c509 c572 c565 c628 c618 c610 c686 c676 c659 c734 c719 c783 c794 c777 c3144 c835
  have c3455 := derive57_3455 z c535 c22 c2828 c2725 c3454 c525 c427 c2633 c3452 c2495 c2442 c2391 c3450 c325 c279 c375 c3453 c273 c3408 c2823 c3175 c2587 c2483 c3167 c2345 c2292 c3325 c483 c3150 c633 c591 c644 c692 c741 c3414 c46 c322 c418 c371 c3329 c467 c365 c310 c410 c574 c577 c520 c259 c216 c630 c624 c515 c160 c686 c676 c725 c560 c109 c734 c609 c64 c783 c794 c672 c665 c6 c846 c3144 c891 c718 c710 c2809 c3149 c884 c767 c759 c2766 c2772 c826 c875 c933 c944 c815 c819 c2710 c2659 c2718 c996 c1041 c3203 c860 c871 c924 c2679 c2667 c909 c965 c927 c974 c2575 c2619 c2616 c1010 c1059 c1021 c985 c982 c3182 c2570 c2560 c2509 c1071 c1032 c1038 c2437 c2527 c2523 c2466 c1115 c1084 c1094 c1080 c2333 c2426 c2473 c2420 c2410 c2359 c1160 c3288 c1130 c1142 c1122 c2375 c2370 c1209 c1283 c1175 c1191 c1168 c2327 c2323 c2316 c1244 c1228 c1217 c2285 c2281 c2273 c2260 c2209 c1292 c1341 c1276 c1325 c1269 c1265 c2231 c2238 c2223 c2166 c1336 c1321 c1310 c1359 c2184 c2180 c2173 c2110 c2059 c1394 c1384 c1433 c1374 c1377 c1415 c2133 c2126 c2120 c2070 c2016 c1960 c1442 c1430 c1424 c1471 c1460 c2087 c2075 c2023 c1909 c1491 c1486 c1476 c1527 c1509 c1521 c2034 c2027 c2961 c1973 c3189 c1534 c1585 c1565 c1577 c1574 c1926 c1920 c1592 c1621 c1635 c1632 c1872 c1674 c1682 c1818 c1724
  have c3456 := derive57_3456 z c577 c522 c518 c676 c629 c470 c777 c624 c510 c3404 c559 c671 c615
  have c3457 := derive57_3457 z c926 c930 c878 c874
  have c3458 := derive57_3458 z c3457 c3414 c46 c878 c976 c929 c820 c924 c1025 c816 c866 c916 c966 c972 c1022 c1067 c1078 c1136 c1126 c1233 c1175 c3151 c1228 c1286 c1276 c1325 c1334 c1383 c1446 c3195 c3155
  have c3459 := derive57_3459 z c3155 c1484 c1325 c1436 c1376
  have c3460 := derive57_3460 z c1634 c1638 c1586 c1582 c1526
  have c3461 := derive57_3461 z c1742 c1791
  have c3462 := derive57_3462 z c1376 c1436 c1425 c1533 c3460
  have c3463 := derive57_3463 z c1276 c1225 c1177 c1126 c1027 c1018 c1067 c1168 c1217 c3462 c1328 c1324 c1380 c1436 c1426 c1533 c1475 c1638 c1586 c1582
  have c3464 := derive57_3464 z c1233 c1341 c3414 c46 c1334 c1383 c1285 c1394 c1446 c1491 c3459 c3189 c1592 c3347 c3461 c1798 c1745 c1694 c1689 c3463 c1275 c1325 c3179 c3154 c1227 c1178 c1224 c1318 c1378 c1436 c1426 c1533 c1475 c1638 c1586 c1582
  have c3465 := derive57_3465 z c1379 c1475 c1580 c1576 c1528 c1524 c1468 c1374 c1318 c1267 c1224 c1230 c1168 c1125 c1117 c1028 c1074
  have c3466 := derive57_3466 z c1286 c1492 c1543 c1393 c1337 c1384 c1433 c1281 c1332 c1485 c1534 c1636 c3465 c1380 c1429 c1368 c1317 c1274 c1218 c1228 c1178
  have c3467 := derive57_3467 z c3414 c46 c1497 c1446 c1394 c1390
  have c3468 := derive57_3468 z c1286 c1492 c1393 c1337 c1332 c1384 c1433 c3414 c46 c3466 c3189 c1642 c1595 c1486 c1743 c1638 c1426 c1687 c1482 c1626 c1532
  have c3469 := derive57_3469 z c1492 c1393 c1384 c1433 c3414 c1693 c1798 c3468 c1634 c1583 c1540
  have c3471 := derive57_3471 z c1426 c1430 c1380 c1367 c1324 c1268 c1228 c1217 c1126 c1174 c1027 c1118 c1067
  have c3472 := derive57_3472 z c3461 c3469 c1694
  have c3473 := derive57_3473 z c1286 c3414 c3467 c1492 c1393 c1337 c1384 c1433 c1281 c1332 c3471 c1486 c3189 c3347 c3472 c1592
  have c3474 := derive57_3474 z c1175 c1226
  have c3475 := derive57_3475 z c1041 c3414 c46 c933 c3457 c986 c1034 c1083 c1146 c1094 c1191 c1244 c1341 c3458 c877 c975 c868 c917 c3339 c1136 c1233 c3464 c1286 c3473 c3474 c1282 c1338 c1394 c1442 c1491
  have c3476 := derive57_3476 z c1041 c933 c3414 c46 c779 c724 c767 c3059 c669 c3457 c986 c1034 c1083 c1094 c1146 c1191 c1244 c3393 c1341 c3475 c709 c760 c820 c878 c868 c917 c975 c3339 c1136 c1233 c3464 c1286 c3473 c3474 c1282 c1338 c1394 c1442 c1491
  have c3477 := derive57_3477 z c1380 c1429 c1368 c1317 c1274
  have c3478 := derive57_3478 z c3414 c46 c1083 c1146 c1094 c1191 c1244 c1341 c1025 c3194 c1286 c1077 c1126 c3474 c1228 c1282 c1338 c1332 c1394 c1384 c1433 c3471 c1442 c1486 c1491 c3189 c1534 c1592 c3347 c1583 c3461 c1694 c1636 c3477 c1379 c1475 c1580 c1576 c1528 c1524 c1468 c1374 c1318 c1224 c1168 c1117
  have c3479 := derive57_3479 z c1022 c1018 c970 c910 c966
  have c3480 := derive57_3480 z c1041 c933 c3414 c46 c470 c568 c521 c617 c516 c465 c360 c315 c265 c215 c165 c115 c63 c11 c2815 c2772 c2765 c2667 c3183 c3182 c2529 c2437 c2425 c3186 c3185 c3476 c718 c727 c670 c826 c774 c610 c875 c3392 c666 c716 c766 c816 c822 c872 c917 c928 c986 c2958 c1034 c1025 c1083 c1094 c1146 c1191 c1244 c3479 c1078 c1136 c1233 c3464 c3478
  have c3481 := derive57_3481 z c1083 c1136 c1233 c1041 c3414 c46 c1146 c1094 c1191 c1244 c1341 c975 c1025 c3478 c1126 c1334 c1383 c1285 c1175 c1446 c1276 c3459 c3195
  have c3482 := derive57_3482 z c1233 c1341 c1028 c1126 c1079 c1175 c1023 c3464 c1286 c3473 c1282 c1338 c1394 c1442 c1491
  have c3483 := derive57_3483 z c3474 c1230 c1178 c1174 c1118 c1067
  have c3484 := derive57_3484 z c1178 c1229 c1173 c3246 c1122 c1070 c959 c1066
  have c3485 := derive57_3485 z c1041 c933 c3393 c3414 c46 c986 c1034 c1083 c1146 c1094 c1191 c1244 c1341 c1136 c1233 c3481 c976 c877 c3482 c1027 c1125 c3483 c1286 c1334 c1383 c3464 c1394 c1446 c1017 c919 c1491 c3459 c3189 c1592 c3347 c3461 c1798 c1694 c1745 c1689 c3484 c1177 c1275 c3462 c1328 c3257 c1168 c1217 c1324 c1380 c1436 c1426 c1475 c1533 c1638 c1586 c1582
  have c3486 := derive57_3486 z c1018 c967 c927 c924 c878
  have c3487 := derive57_3487 z c668 c672 c3331 c620 c509 c616
  have c3488 := derive57_3488 z c1080 c975 c3486 c929 c878 c968 c972 c873 c1022 c959 c916 c860 c820 c809 c718 c766 c619 c659 c710
  have c3489 := derive57_3489 z c1041 c933 c986 c1034 c1083 c1094 c3485 c1135 c1187 c1131 c3488 c1078 c976 c3339 c1028 c877 c968 c917
  have c3490 := derive57_3490 z c3489 c3386 c3457 c767
  have c3491 := derive57_3491 z c2725 c22 c2828 c3450 c325 c279 c375 c535 c3453 c273 c3408 c2823 c3175 c223 c173 c3455 c321 c3176 c2679 c2575 c3454 c427 c417 c525 c2633 c3452 c2495 c2442 c2391 c2587 c2483 c3167 c2345 c2292 c2241 c3325 c591 c483 c3150 c644 c692 c741 c3414 c46 c846 c3144 c3148 c3149 c884 c784 c794 c933 c685 c891 c996 c944 c3203 c3456 c578 c3024 c3480 c469 c567 c3177 c315 c265 c215 c165 c115 c63 c11 c2815 c2772 c2765 c2667 c3183 c3182 c2529 c2437 c2425 c3186 c3185 c3487 c728 c3059 c3490
  have c3492 := derive57_3492 z c626 c3024 c686 c738 c783
  have c3493 := derive57_3493 z c2725 c22 c2828 c591 c483 c3450 c375 c3150 c644 c692 c535 c633 c3454 c427 c525 c3455 c417 c3491 c3492 c578 c518 c574 c630 c686 c734 c783
  have c3494 := derive57_3494 z c3450 c375 c3414 c46 c536 c587 c634 c480 c476 c582 c683 c428 c468 c517 c573 c629 c618 c679 c735 c790 c3148 c3137
  have c3495 := derive57_3495 z c2776 c483 c3450 c375 c3150 c591 c644 c692 c741 c3494 c3493 c2541
  have c3496 := derive57_3496 z c3313 c283 c3316 c3414 c46 c3451 c240 c291 c396 c344 c441 c243 c3077 c147 c2858 c92 c134 c87 c237 c38 c2841 c3450 c434 c385 c483 c494 c375 c325 c546 c3150 c279 c231 c591 c644 c181 c3239 c692 c131 c2838 c22 c741 c2795 c34 c2742 c2783 c2691 c3494 c535 c3453 c273 c3408 c3325 c19 c2830 c2776 c2725 c2737 c2688 c2633 c2645 c3495 c2596
  have c3497 := derive57_3497 z c3313 c3450 c3414 c46 c283 c3316 c3451 c240 c291 c344 c396 c441 c3496 c386 c381 c426 c437 c475 c487 c493 c531 c540 c546 c576 c587 c592 c625 c643 c637 c693 c690 c681 c3068 c740 c726 c790 c796 c775 c846 c891 c838 c831 c884 c3305 c933 c944 c925 c996 c1041 c3203 c985 c981 c1026 c1037 c1075 c1093 c1090 c1131 c3192 c1187
  have c3498 := derive57_3498 z c3313 c3497 c3216 c334 c3450 c3414 c46 c439 c436 c493 c534 c592 c543 c641 c442 c391 c292 c241 c3317 c2858 c3077 c3227 c3222 c3445 c147 c3446 c326 c189 c92 c38 c226 c431 c87 c34 c2841 c175 c476 c525 c79 c588 c581 c21 c634 c626 c3024 c2838 c2832 c694 c683 c731 c735 c2795 c2784 c2776 c2725 c742 c791 c3059 c776 c787 c2742 c2733 c3134 c2682 c840 c881 c843 c2691 c2643 c2639 c2589 c2626 c2575 c890 c926 c975 c3069 c2596 c2532 c2538 c946 c940 c987 c1031 c2542 c3119 c2425 c2484 c992 c1041 c1076 c2491 c2445 c2433 c1038 c1125 c2392 c2385 c2382 c1084 c1133 c1094 c1181 c2341 c2326 c2336 c2275 c1142 c1226 c1275 c2286 c2293 c1191 c1185 c2239 c2232 c2247 c1243 c1240 c2196 c2189 c2176 c1296 c1290 c1338 c2142 c2125 c2136 c1342 c1331 c1384 c1433 c2091 c2088 c2082 c1391 c1376 c1444 c2034 c2045 c1983 c2026 c1425 c1481 c1492 c1541 c1992 c1975 c1485 c1537 c1941 c1932 c1935 c1590 c1593 c1886 c1876 c1640 c1648 c1846 c1825 c1690 c1788
  have c3499 := derive57_3499 z c3313 c334 c3314 c292 c341 c394 c435 c375 c326 c275 c3222 c287 c3443 c2857 c192 c183 c3126 c93 c137 c176 c3055
  have c3500 := derive57_3500 z c3313 c3497 c3216 c334 c3450 c3499 c436 c439 c3414 c46 c534 c3498 c546 c441 c488 c344 c432 c291 c325 c285 c243 c239 c3077 c196
  have c3501 := derive57_3501 z c3313 c3450 c3414 c46 c3497 c334 c3216 c3499 c439 c436 c493 c3500 c540 c583 c490 c487 c544 c643 c441 c431 c482 c592 c344 c326 c378 c291 c275 c3222 c287 c3443 c2857 c192 c183 c3126 c93 c87 c137 c35 c42 c180 c176 c131 c2842 c2864 c3239 c229 c79 c2791 c2692 c2743 c2641 c2838 c223 c168 c2831 c2733 c268 c117 c3417 c373 c72 c2595 c418 c14 c2542 c467 c2817 c2491 c3017 c523 c3003 c568 c2780 c2774 c576 c2726 c2718 c2667 c625 c636 c2675 c2687 c2624 c2627 c673 c694 c684 c3006 c2583 c2578 c2568 c2517 c718 c729 c742 c791 c733 c2535 c2531 c2474 c767 c782 c785 c840 c3088 c2488 c2481 c2428 c2418 c823 c843 c890 c882 c2434 c2445 c2367 c2378 c3402 c3069 c946 c940 c932 c2383 c2392 c2324 c2268 c2335 c2331 c917 c992 c1041 c988 c982 c2343 c2278 c2217 c2289 c2293 c973 c1038 c2228 c2174 c2239 c2247 c1029 c1018 c1067 c1083 c1094 c2181 c2128 c2118 c2196 c2189 c1079 c1123 c1146 c2138 c2078 c2067 c2142 c1135 c1132 c1179 c1168 c1191 c2084 c2033 c2030 c2024 c2091 c1188 c1229 c1217 c1244 c2045 c1996 c1976 c1987 c1968 c1234 c1285 c1273 c1292 c1341 c1941 c1925 c1934 c1917 c1280 c1318 c1883 c1895 c1877 c1874 c1336 c1326 c1375 c1367 c1846 c1835 c1831 c1818 c1394 c1384 c1433 c1427 c1788 c1767 c1442 c1485 c1482 c1734 c1683 c1730 c1584 c1532 c1637 c1632
  have c3502 := derive57_3502 z c3450 c275 c3501 c286 c3446
  have c3503 := derive57_3503 z c3501 c3450 c275 c3502 c284 c233 c3443
  have c3504 := derive57_3504 z c3313 c3501 c3503 c288 c3227 c2857 c3126 c241 c192 c93 c138 c3443 c175 c226
  have c3505 := derive57_3505 z c3313 c3450 c3501 c343 c3503 c288 c3227 c3504 c233 c337 c282 c390 c3208 c3215
  have c3506 := derive57_3506 z c3313 c3227 c241 c292 c341 c234 c3208 c3217 c3215
  have c3507 := derive57_3507 z c3505 c3313 c3227 c2857 c3126 c43 c241 c3084 c192 c152 c93 c234 c183 c87 c35 c2846 c2792 c2741 c2839 c292 c341 c137 c285 c3506 c282 c180 c176 c338 c332 c230 c3239 c131 c384 c433 c394 c217 c167 c273 c22 c442 c124 c318 c3409 c2831 c491 c66 c379 c430 c423 c2781 c2788 c13 c2824 c476 c486 c468 c2738 c2768 c525 c534 c544 c583 c517 c573 c2683 c2695 c2728 c2717 c592 c577 c629 c618 c2646 c2680 c2674 c641 c635 c682 c667 c2591 c3324 c2637 c2626 c2575 c2618 c2567 c693 c690 c732 c723 c3121 c2533 c2527 c2524 c746 c740 c782 c788 c768 c2492 c2481 c2485 c2468 c792 c834 c829 c817 c2441 c2431 c2438 c2417 c841 c894 c883 c880 c873 c2384 c2395 c2380 c2374 c942 c936 c984 c926 c975 c918 c2333 c2342 c2326 c2275 c2318 c2267 c991 c1044 c1033 c967 c2291 c2287 c2227 c2224 c1092 c1141 c1027 c1023 c3172 c2245 c2178 c2168 c2117 c1085 c1082 c1068 c2183 c2192 c2135 c2128 c2074 c1132 c1138 c1117 c2141 c2093 c2089 c2081 c2018 c1967 c2028 c1184 c1233 c1194 c3298 c1180 c1173 c2046 c2039 c1988 c1981 c1930 c1293 c1226 c1275 c1218 c1992 c1934 c1924 c1876 c1286 c1267 c1323 c1941 c1883 c1895 c1868 c1825 c1837 c1334 c1383 c1344 c1327 c1379 c1842 c1817 c1788 c1443 c1392 c1435 c1791 c1777 c1774 c1733 c1745 c1493 c1490 c1728 c1692 c1540 c1681 c1638
  have c3508 := derive57_3508 z c3505 c3313 c3227 c241 c292 c341 c3507 c286 c334 c394 c3084 c192 c152 c3216 c446 c491 c2857 c3126 c43 c93 c234 c183 c87 c35 c2846 c2792 c2741 c2839 c137 c276 c180 c176 c325 c3499 c3055 c3239 c229 c131 c432 c378 c22 c223 c168 c482 c488 c2831 c268 c117 c534 c544 c583 c2781 c2788 c373 c72 c592 c2738 c418 c14 c641 c2683 c2695 c467 c2817 c2646 c3017 c523 c3003 c568 c2774 c2591 c3324 c576 c2728 c2718 c2667 c3121 c625 c636 c2678 c2624 c2492 c673 c694 c684 c677 c2635 c2631 c2578 c2568 c2517 c2441 c718 c729 c742 c791 c733 c2534 c2528 c2480 c2474 c767 c782 c785 c840 c2483 c2426 c2437 c2418 c832 c823 c843 c896 c890 c2375 c2384 c2395 c2367 c882 c3402 c942 c2335 c2342 c2327 c2324 c2268 c938 c932 c917 c991 c2291 c2285 c2281 c2217 c984 c973 c980 c2243 c2239 c2228 c2174 c1044 c1033 c1018 c1067 c1026 c2196 c2189 c2181 c2128 c2118 c1092 c1141 c1086 c1075 c2142 c2138 c2078 c2067 c1134 c1127 c1123 c2091 c2088 c2033 c2030 c2024 c1183 c1194 c3298 c1179 c1168 c2045 c1976 c1987 c1968 c1291 c1232 c1235 c1217 c1992 c1925 c1934 c1917 c1288 c1282 c1273 c1941 c1883 c1895 c1877 c1874 c1334 c1383 c1344 c1329 c1318 c1842 c1835 c1831 c1781 c1818 c1443 c1392 c1379 c1788 c1767 c1435 c1734 c1683 c1730 c1490 c1584 c1676 c1637
  have c3509 := derive57_3509 z c3505 c2441 c2683 c328 c426 c380 c435 c482 c324 c368 c534 c268 c417 c583 c174 c473 c118 c518 c529 c567 c65 c579 c623 c20 c632 c635 c679 c668 c717 c2818 c693 c690 c732 c773 c2767 c746 c740 c782 c788 c829 c818 c2730 c2724 c2668 c792 c834 c879 c867 c2676 c2625 c2617 c841 c894 c883 c935 c932 c923 c2637 c2577 c2574 c2518 c942 c993 c988 c982 c968 c2533 c2528 c2467 c1044 c1034 c1029 c1017 c2481 c2485 c2424 c1092 c1141 c1083 c1080 c1073 c2431 c2438 c2368 c2378 c1136 c2905 c1126 c1118 c2384 c2395 c2317 c2328 c2335 c1184 c1233 c1194 c3298 c1227 c1175 c1223 c2342 c2285 c2281 c2274 c1293 c1285 c1282 c1268 c2291 c2243 c2239 c2228 c2218 c1340 c1332 c1343 c1317 c2196 c2189 c2181 c2167 c1390 c1382 c1398 c1373 c2142 c2131 c2138 c2124 c1446 c1440 c1432 c1418 c2091 c2088 c2033 c2078 c2068 c1488 c1482 c1467 c2045 c2017 c2028 c1534 c1530 c1523 c1568 c1992 c1985 c1981 c1974 c1583 c1576 c1617 c1938 c1931 c1918 c1636 c1625 c1673 c1677 c1884 c1867 c1729 c1830
  have c3510 := derive57_3510 z c586 c2914 c526 c530 c367 c478 c474
  have c3511 := derive57_3511 z c576 c625 c524 c941 c2683 c22 c179 c317 c420 c218 c222 c271 c173 c210 c265 c310 c123 c159 c415 c71 c19 c116 c460 c2823 c58 c509 c2773 c2723 c5 c572 c565 c610 c2730 c2680 c2816 c3052 c659 c2625 c2637 c2760 c678 c667 c715 c719 c760 c2533 c2709 c2666 c736 c726 c3426 c777 c821 c809 c865 c2672 c2610 c833 c827 c874 c910 c921 c959 c2618 c2567 c2559 c2942 c882 c885 c971 c1015 c980 c1022 c2579 c2530 c2519 c2516 c2460 c994 c984 c932 c1030 c1060 c1109 c1068 c2475 c2487 c2470 c2420 c2409 c1042 c1033 c1086 c1075 c1117 c1128 c2438 c2427 c2380 c2366 c1091 c1134 c1180 c1165 c1169 c2395 c2383 c2373 c2337 c2326 c2275 c2310 c2320 c1144 c1183 c1225 c1210 c1221 c2342 c2284 c2233 c2259 c2270 c1192 c1236 c1271 c1259 c1277 c2291 c2245 c2196 c2216 c2227 c2223 c1241 c2919 c1284 c1294 c1330 c1324 c1315 c1360 c1335 c2185 c2160 c2170 c2181 c1391 c1386 c1376 c1371 c1421 c2131 c2109 c2120 c2138 c1444 c1434 c1425 c1477 c1474 c2066 c2073 c2080 c2084 c2033 c1492 c1541 c1483 c1535 c1532 c1524 c2010 c2020 c1959 c2030 c1590 c1582 c1574 c1970 c1916 c1975 c1987 c1646 c1632 c1624 c1927 c1860 c1809 c1923 c1688 c1674 c1873 c1730 c1772
  have c3512 := derive57_3512 z c941 c2683 c22 c179 c478 c529 c576 c473 c524 c625 c3511 c318 c2916 c3427 c267 c3052 c622 c677 c674 c173 c221 c572 c732 c735 c724 c123 c216 c609 c782 c774 c834 c71 c19 c160 c665 c830 c824 c883 c2823 c109 c710 c876 c936 c2773 c2723 c64 c759 c925 c994 c984 c2730 c2680 c6 c815 c1042 c1033 c2625 c2637 c2809 c860 c871 c1091 c2533 c2766 c921 c909 c3272 c2710 c2659 c977 c974 c965 c1086 c1076 c2670 c2616 c2622 c1024 c1010 c3051 c1134 c1144 c1125 c2560 c2509 c2579 c2568 c2517 c1059 c1071 c1183 c3049 c1192 c2466 c2526 c2475 c1122 c1115 c1236 c1226 c1275 c1241 c2410 c2359 c2487 c2469 c2438 c1168 c1160 c1284 c1294 c1335 c2427 c2423 c2395 c3366 c2383 c1217 c1209 c1265 c1391 c2373 c2342 c2337 c2326 c2275 c2322 c1269 c1321 c1310 c1359 c2268 c2316 c2291 c2284 c2233 c1327 c1374 c1415 c2229 c2217 c2260 c2209 c2245 c2196 c1385 c1382 c1424 c1471 c1460 c2176 c2187 c2166 c2169 c2141 c1443 c1440 c1432 c1521 c2125 c2134 c2110 c2059 c2120 c1496 c1490 c1482 c2095 c2083 c2070 c2016 c1960 c2077 c1538 c1532 c2042 c2031 c2023 c1970 c1909 c2035 c1580 c1626 c1988 c1981 c1930 c1920 c1872 c1675 c1876 c1818 c1825 c1779
  have c3514 := derive57_3514 z c2890 c2472 c2521 c2515 c2560
  have c3519 := derive57_3519 z c3363 c2125 c2175 c2079 c2279 c2228 c2274 c2223 c2118 c2122 c2172 c2159 c2215 c2260 c2321 c2309 c2418 c2365 c2519 c2410 c2459
  have c3522 := derive57_3522 z c1744 c1795 c1790 c1838 c1887 c1881
  have c3523 := derive57_3523 z c2083 c2037 c1984 c1945 c1841 c1933 c2026 c3344 c1975 c3522 c1691 c1594 c1645 c3353 c1640
  have c3524 := derive57_3524 z c1594 c1692 c1645 c3353 c1640
  have c3525 := derive57_3525 z c3505 c2233 c2134 c2095 c2042 c1991 c2083 c2037 c1984 c1945 c1841 c1933 c1241 c1185 c3288 c1283 c3115 c1294 c1391 c3114 c1444 c1492 c3523 c2125 c2025 c2176 c3343 c3524 c1691 c1744 c1795 c3522 c1790 c1926 c1887
  have c3526 := derive57_3526 z c1744 c1795 c3522 c1790 c1975 c1926 c1887
  have c3527 := derive57_3527 z c1186 c1133 c1036 c1087 c1082 c1176 c1236 c1284 c1294 c1333 c1391 c2955 c1444 c1492 c1541 c3524
  have c3528 := derive57_3528 z c3353 c1684
  have c3529 := derive57_3529 z c1587 c1538 c1526 c1475 c1432
  have c3530 := derive57_3530 z c1737 c1686 c1732 c1780 c3378 c1829 c1917 c1823
  have c3531 := derive57_3531 z c1290 c1345 c1333 c1391 c1495 c1444 c1490 c1386 c3529
  have c3532 := derive57_3532 z c1388 c1484 c1437 c1585 c1431 c1576 c1525
  have c3533 := derive57_3533 z c1829 c1726 c1778 c1675 c1773 c3532 c1387 c1483 c1587 c1536 c1531 c1629 c1426 c1430 c1668 c1480 c1623 c1467 c1523
  have c3534 := derive57_3534 z c1587 c1536 c1582 c1630 c1679 c1673
  have c3535 := derive57_3535 z c1483 c1585 c1388 c1437 c3532 c1431 c1575 c1476
  have c3536 := derive57_3536 z c3505 c3313 c241 c3084 c2083 c2037 c1984 c1933 c1896 c192 c152 c1945 c1841 c3526 c1793 c1691 c1977 c1975 c1926 c1887 c1875 c1783 c3528 c1645 c1592 c1541 c3530 c1633 c1735 c3531 c1284 c1293 c1392 c3274 c1493 c3533 c1725 c1827 c3535 c1587 c3534 c1630 c1767 c1667 c1718
  have c3537 := derive57_3537 z c3505 c3313 c1541 c241 c3084 c192 c152 c1634 c3531 c1735 c1284 c1726 c1293 c1675 c1392 c3274 c1493 c3535 c3532 c1587 c1536 c1387 c1531 c1629 c1426 c1430 c1480 c1467 c1523 c1568
  have c3538 := derive57_3538 z c1630 c1578 c1618 c1667 c1723
  have c3539 := derive57_3539 z c1633 c1681 c1391 c1493 c1294 c1345 c3274 c3532 c1535 c1387 c3538 c1525 c1426 c1430 c1479 c1381 c1418 c1331 c1367 c1226 c1324 c1238 c1268 c1133 c1217 c1036 c1087 c1180 c1082
  have c3540 := derive57_3540 z c3505 c3313 c3536 c241 c3084 c2083 c2037 c1984 c1933 c1896 c192 c152 c1945 c1841 c3526 c1793 c1691 c1784 c3528 c1885 c1645 c1876 c1592 c1541 c1825 c3537 c1633 c1583 c1737 c1686 c1681 c1779 c3539 c1495 c3368 c1537 c1774 c1576 c1718 c1630 c1667
  have c3541 := derive57_3541 z c1676 c1780 c1728 c1577 c1724 c1668 c1617
  have c3542 := derive57_3542 z c1629 c1525 c1426 c1430 c1479 c1473 c1518 c1567
  have c3543 := derive57_3543 z c3505 c3313 c241 c3084 c2083 c2037 c1984 c1933 c1896 c1945 c1841 c192 c152 c3526 c1691 c1793 c3527 c3540 c1733 c1783 c3353 c1634 c3376 c1887 c1836 c1645 c1685 c1583 c1391 c1831 c1592 c1345 c3274 c1493 c1535 c1484 c1387 c3541 c1778 c1675 c3542 c1627 c1526 c1578 c1475 c1573 c1624 c1429 c1468 c1472 c1722 c1718 c1522 c1672 c1509 c1659 c1565
  have c3544 := derive57_3544 z c3505 c3313 c941 c833 c2942 c994 c1042 c1091 c2940 c885 c983 c2969 c1144 c1192 c1241 c2683 c3324 c22 c241 c3084 c192 c152 c318 c2945 c267 c173 c221 c123 c3421 c71 c19 c215 c2823 c165 c2773 c2723 c115 c2730 c2680 c63 c2625 c2637 c11 c2815 c2533 c2765 c2715 c2672 c2665 c2618 c2567 c2579 c2530 c2475 c2487 c2438 c2395 c3366 c2383 c2342 c2337 c2291 c2284 c2233 c2245 c2196 c2141 c3514 c2429 c2325 c3348 c3118 c2134 c2095 c2083 c2042 c1991 c3519 c2037 c1984 c1933 c1896 c3525 c3543 c3344 c3343 c2125 c2176
  have c3545 := derive57_3545 z c3505 c3313 c2492 c2441 c2683 c3324 c22 c225 c179 c275 c241 c292 c341 c394 c3084 c192 c152 c446 c491 c488 c544 c592 c641 c3509 c376 c327 c436 c533 c2913 c694 c742 c791 c3510 c585 c683 c2915 c844 c892 c3512 c477 c575 c2923 c736 c3544 c317 c419 c218 c222 c271 c265 c310 c359
  have c3546 := derive57_3546 z c3505 c3313 c3227 c234 c2857 c241 c192 c183 c3126 c43 c3084 c292 c93 c152 c87 c137 c35 c2846 c2839 c2792 c2741 c3507 c286 c334 c3216 c3508 c275 c225 c3239 c131 c22 c2831 c2781 c2788 c2738 c2683 c2695 c2646 c2591 c3324 c3121 c3545 c3218 c432 c328 c379 c436 c475 c3011 c3018 c533 c3221
  have c3548 := derive57_3548 z c3313 c288 c330
  have c3549 := derive57_3549 z c3505 c3313 c3546 c150 c243 c3099 c292 c341 c287 c331 c337 c390 c381 c393 c446 c437 c426 c475 c492 c541 c3107 c538 c594
  have c3550 := derive57_3550 z c3505 c2741 c150 c432 c379 c436 c475 c318 c373 c3018 c533 c267 c418 c467 c544 c596 c224 c168 c527 c523 c3003 c568 c641 c117 c582 c585 c629 c72 c638 c684 c673 c24 c14 c694 c680 c733 c718 c2828 c2817 c742 c791 c726 c767 c2785 c2781 c2774 c786 c775 c827 c2731 c2738 c2718 c2667 c844 c834 c823 c885 c2695 c2684 c2678 c2624 c2630 c892 c879 c3402 c2642 c2633 c2568 c2517 c2587 c2576 c941 c935 c932 c917 c2591 c2534 c2477 c2545 c2525 c993 c990 c982 c973 c2483 c2431 c2492 c2474 c1046 c1040 c1032 c1018 c2441 c2435 c2418 c1092 c1141 c1088 c1082 c1067 c2393 c2381 c2389 c2367 c1134 c1130 c1123 c2331 c2346 c2339 c2324 c2268 c1183 c1194 c3298 c1176 c1168 c2281 c2288 c2292 c2217 c1291 c1225 c1236 c1217 c2228 c2234 c2241 c2174 c2118 c1288 c1333 c1273 c1277 c2195 c2183 c2180 c2067 c1344 c1318 c1329 c1382 c2142 c2126 c2137 c1392 c1367 c1423 c1385 c1438 c1432 c2091 c2075 c2084 c2033 c1441 c1468 c1494 c1484 c1479 c2024 c2045 c2027 c3268 c1517 c1542 c1533 c1529 c1978 c1968 c1992 c1573 c1618 c1585 c1582 c1938 c1917 c1629 c1667 c1643 c1640 c1679 c1880 c1723 c1690 c1732 c1779
  have c3551 := derive57_3551 z c3505 c3313 c3546 c150 c243 c2858 c3445 c189 c146 c37 c3131 c2792 c2843 c3099 c292 c341 c3077 c139 c3549 c288 c326 c3548 c334 c3216 c281 c394 c446 c231 c491 c181 c131 c79 c86 c2833 c3550 c488 c426 c544 c435 c592 c534 c3109
  have c3553 := derive57_3553 z c3505 c3313 c3551 c3546 c150 c243 c2858 c3445 c189 c146 c37 c3099 c292 c341 c3077 c139 c287 c325 c338 c376 c3218 c384 c433 c394 c481 c442 c491 c485 c537 c596 c3110
  have c3554 := derive57_3554 z c2826 c2830 c26 c2817 c13 c3420 c71 c167 c223 c268
  have c3555 := derive57_3555 z c26 c2828 c14 c65 c123 c168 c217 c273
  have c3556 := derive57_3556 z c2625 c2533 c1042 c1091 c372 c421 c468 c360 c309 c415 c517 c266 c460 c210 c509 c565 c159 c569 c621 c610 c116 c627 c671 c659 c58 c726 c722 c715 c760 c2816 c775 c768 c817 c809 c865 c2760 c828 c869 c910 c2709 c2666 c886 c3305 c3041 c927 c921 c971 c959 c2669 c2610 c2620 c983 c1144 c977 c1024 c1015 c2559 c2577 c2573 c1192 c1032 c1035 c1074 c1060 c1109 c2530 c2523 c2516 c1241 c1082 c1134 c1130 c1121 c1172 c1165 c2487 c2476 c2425 c2470 c2901 c1183 c3043 c1176 c1218 c1210 c2434 c2420 c2409 c1225 c1236 c1267 c1259 c2395 c2383 c2377 c2373 c2366 c2310 c1278 c1284 c1294 c1333 c1315 c1360 c2342 c2335 c2331 c2323 c2259 c2270 c1326 c1375 c1319 c1391 c2955 c1371 c1421 c1409 c2281 c2288 c2216 c2160 c2223 c2230 c1434 c1444 c1483 c1427 c1480 c1474 c1465 c2176 c2234 c2170 c2109 c1492 c1541 c1536 c1526 c1510 c1521 c2125 c2183 c2120 c2066 c1594 c1584 c1633 c1575 c1571 c2137 c2077 c2073 c2010 c2020 c1959 c1642 c1691 c1627 c2084 c1685 c1682 c2030 c1740 c1732 c1976 c1925 c1782 c1922 c1879
  have c3557 := derive57_3557 z c6 c57 c115 c160 c209 c265 c310
  have c3558 := derive57_3558 z c2326 c3519 c2427
  have c3559 := derive57_3559 z c2533 c2526 c2487 c2383 c3366 c2337 c3365 c2233 c3558 c2187 c2245 c2325 c3334
  have c3560 := derive57_3560 z c1784 c1885 c1825 c1645 c1592 c1633 c1737 c1686 c1779 c3539 c3368 c1818 c1867
  have c3561 := derive57_3561 z c3505 c1975 c150 c2083 c2037 c1984 c1933 c1896 c1945 c1841 c3526 c1793 c1691 c1784 c3528 c1885 c1645 c1876 c1927 c1592 c1541 c1825 c3560 c3531 c1634 c1284 c1735 c1293 c1726 c1675 c1392 c3274 c1493 c3535 c1484 c1536 c1587 c1387 c1531 c1629 c1426 c1430 c1480 c1467 c1523 c1568
  have c3563 := derive57_3563 z c3505 c2083 c2037 c1984 c1933 c150 c1896 c1945 c1841 c3526 c1691 c984 c3561 c885 c3527
  have c3564 := derive57_3564 z c568 c572 c520 c516 c460
  have c3565 := derive57_3565 z c1633 c1686 c1737 c1732 c1645 c1592 c1784 c1885 c1875 c3560 c1779 c1979 c3539 c1923 c3368 c1818
  have c3566 := derive57_3566 z c1784 c1885 c1633 c3565 c1876 c3530 c1977
  have c3567 := derive57_3567 z c3505 c150 c2083 c2037 c1984 c1933 c1896 c1945 c1841 c3526 c1793 c1691 c1784 c3528 c3563 c1885 c1645 c1592 c1541 c3566 c3531 c1634 c1284 c1735 c1293 c1392 c3274 c1493 c3535 c1484 c1536 c1587 c1387 c1582 c1531 c1426 c1430 c1480 c1467 c1523 c1568 c1629 c1617 c1726 c3534 c1827 c1718 c1767
  have c3568 := derive57_3568 z c3505 c150 c2083 c2037 c1984 c1933 c1896 c1945 c1841 c3526 c1793 c1691 c3527 c3567 c1733 c1783 c3353 c1634 c3376 c1887 c1836 c1645 c1685 c1583 c1391 c1831 c1592 c1345 c3274 c1493 c1484 c1535 c1387 c3541 c1778 c1675 c3542 c1627 c1526 c1578 c1475 c1573 c1624 c1429 c1468 c1472 c1722 c1718 c1522 c1672 c1509 c1659 c1565
  have c3569 := derive57_3569 z c3505 c2083 c2037 c1984 c1933 c150 c1896 c1945 c1841 c3526 c1691 c1241 c3568 c1185 c3288 c1283 c1294 c3115 c1391 c3114 c1444 c3524 c1492
  have c3570 := derive57_3570 z c1042 c1091 c3041 c1144 c1192 c3042 c3043
  have c3571 := derive57_3571 z c3505 c2533 c1042 c1091 c2441 c150 c2768 c2820 c2729 c2717 c2625 c3556 c371 c467 c3557 c12 c2815 c64 c3332 c116 c2579 c166 c2526 c2475 c216 c2487 c2438 c266 c2395 c3366 c2383 c366 c2342 c2337 c2291 c3349 c3365 c2233 c2245 c2187 c2196 c2141 c3564 c628 c725 c2939 c885 c983 c3041 c1144 c1192 c3570 c2134 c2083 c2095 c3559 c2046 c1991 c3569 c3341 c3344 c2325 c2125 c3343 c2176
  have c3572 := derive57_3572 z c3461 c1746 c1795 c1789 c1834
  have c3573 := derive57_3573 z c1984 c1933 c1896 c3572 c1841 c1945 c2046 c1995 c2092 c2141 c2193 c2245
  have c3574 := derive57_3574 z c3505 c1890 c1847 c1834 c1783 c1746
  have c3575 := derive57_3575 z c3505 c1984 c1933 c3573 c1893 c3574 c1941 c2046 c1994 c2091 c2147 c2196 c2241
  have c3580 := derive57_3580 z c3041 c3030 c885 c1139 c2939 c937 c984 c725 c775 c828 c932 c1086 c628 c679 c674 c768 c824 c1030 c874 c974 c924
  have c3582 := derive57_3582 z c1042 c1091 c1144 c1192 c1241 c3042 c2919 c1346 c1183 c1290
  have c3585 := derive57_3585 z c1876 c1880 c1929 c1923 c1968 c2017
  have c3587 := derive57_3587 z c2775 c2586 c2576 c2533 c2625 c2487 c2729 c2678 c2529 c2724 c2673 c2622 c2572 c2818 c2822 c2609 c2772 c2665 c2759
  have c3588 := derive57_3588 z c2635 c2680 c2624 c2534 c2574 c2435 c2528 c2518 c2478
  have c3599 := derive57_3599 z c3313 c3505 c3024 c150 c736 c695 c635 c683 c642 c591 c581 c588 c3023 c545 c483 c492 c441 c347 c393 c384 c333 c435 c3551 c425 c478 c530 c518 c567 c623
  have c3600 := derive57_3600 z c3024 c3599 c3091 c682 c632
  have c3605 := derive57_3605 z c533 c584
  have c3606 := derive57_3606 z c3313 c3505 c632 c3605 c640 c684 c733 c150 c593 c539 c483 c589 c641 c545 c694 c3600 c492 c441 c742 c791 c680 c347 c291 c393 c384 c333 c435 c3499 c3546 c3551 c3553 c425 c478 c3510 c281 c243 c239 c2914 c530 c518 c231 c2858 c3077 c189 c324 c617 c181 c131 c146 c139 c268 c668 c79 c86 c37 c217 c174 c729 c717 c34 c2833 c3554 c3131 c118 c782 c785 c773 c2796 c2787 c3555 c2741 c65 c20 c832 c843 c840 c818 c2734 c2683 c2775 c2818 c890 c896 c882 c867 c2695 c2646 c3324 c2767 c2724 c942 c938 c932 c923 c2591 c3121 c2727 c2668 c991 c984 c979 c968 c2492 c2678 c2631 c2617 c2574 c1044 c1033 c1029 c1017 c2441 c2635 c2581 c3588 c2528 c2518 c1092 c1141 c1082 c1085 c1073 c2393 c2485 c2478 c2467 c1132 c1138 c1118 c2389 c2431 c2424 c2381 c1184 c3299 c1194 c1179 c1167 c2346 c2339 c2368 c2331 c1233 c1291 c1230 c1223 c2292 c2281 c2317 c2288 c2903 c1276 c1286 c2241 c2238 c2274 c2218 c1317 c1325 c1344 c1334 c2195 c2183 c2228 c2167 c1377 c1373 c1418 c1385 c1392 c2142 c2091 c2178 c2124 c2068 c1435 c1432 c1467 c1443 c2135 c2131 c2017 c1493 c1490 c1482 c1523 c2081 c2088 c1548 c1540 c1532 c1579 c1568 c2028 c2034 c2045 c1596 c1590 c1638 c1617 c1985 c1974 c1980 c1684 c1680 c1918 c1937 c1926 c1875 c1733 c1781 c1867 c1884 c1827
  have c3607 := derive57_3607 z c3313 c3505 c302 c2862
  have c3608 := derive57_3608 z c3607 c3505 c150
  have c3609 := derive57_3609 z c3505 c3102 c647
  have c3610 := derive57_3610 z c3313 c3505 c3608 c3607 c3605 c483 c589 c586 c3609 c593 c545 c492 c441 c347 c393 c384 c333 c435 c3551 c425 c526 c2913 c582 c3606
  have c3611 := derive57_3611 z c3313 c3608 c3505 c539 c3018 c484 c3101 c491 c445 c396 c341
  have c3612 := derive57_3612 z c3605 c3610 c3611
  have c3613 := derive57_3613 z c3313 c3505 c3100 c347
  have c3614 := derive57_3614 z c3613 c3313 c341
  have c3615 := derive57_3615 z c3613 c3313 c291
  have c3616 := derive57_3616 z c3608 c3613 c440 c393
  have c3617 := derive57_3617 z c3607 c2775 c329 c368 c372 c421 c323 c360 c273 c3325 c309 c223 c173 c19 c266 c3326 c210 c2637 c159 c3571 c116 c2822 c58 c5
  have c3618 := derive57_3618 z c3608 c3607 c2533 c628 c679 c726 c674 c623 c775 c520 c572 c3564 c560 c609 c366 c665 c310 c721 c710 c759 c259 c771 c815 c860 c216 c827 c824 c871 c909 c921 c160 c885 c882 c965 c980 c109 c984 c932 c1010 c1026 c64 c1033 c974 c1059 c1075 c2809 c1134 c1021 c2766 c2772 c1183 c1071 c2710 c2729 c2718 c1127 c1124 c1115 c2659 c2625 c2667 c1180 c1174 c1160 c2619 c2616 c2573 c1236 c1226 c1209 c1221 c1265 c2577 c2560 c2530 c2523 c1284 c1294 c1333 c1275 c1272 c1310 c2476 c2509 c2487 c1391 c1328 c1318 c1359 c2425 c2466 c2472 c2434 c2383 c1386 c1376 c1367 c2410 c2359 c2418 c2395 c2346 c1444 c1434 c1425 c1419 c1415 c2367 c2379 c2291 c1492 c1483 c1477 c1474 c1460 c2316 c2337 c2326 c2319 c1541 c1535 c1532 c1524 c1509 c2260 c2284 c2233 c2275 c2270 c1593 c1590 c1582 c1574 c1624 c1565 c2220 c2209 c2166 c2196 c2227 c1646 c1640 c1632 c1674 c1610 c2173 c2110 c2059 c2120 c2181 c1688 c1682 c1724 c1730 c1659 c2070 c2138 c2080 c1734 c1780 c1825 c1715 c2022 c1771 c1968 c1917 c1874
  have c3619 := derive57_3619 z c410 c459 c519 c515 c571
  have c3620 := derive57_3620 z c3613 c3614 c3615 c3608 c3313 c3607 c3611 c483 c3616 c384 c333 c3546 c243 c2858 c3077 c239 c189 c139 c3553 c3499 c281 c231 c181 c131 c79 c34 c146 c86 c2833 c3551 c329 c3554 c2787 c2734 c2683 c37 c2796 c3131 c2741 c2646 c3555 c2775 c3324 c3121 c2695 c2591 c2492 c2441 c24 c3612 c634 c683 c446 c394 c491 c544 c596 c641 c746 c694 c791 c585 c2915 c844 c892 c941 c435 c576 c3045 c477 c736 c833 c2942 c994 c1042 c1091 c3580 c3582 c1144 c1192 c1241 c3617 c417 c371 c467 c323 c273 c3325 c223 c173 c19 c3326 c2637 c3571 c2822 c3618 c627 c3619 c365 c315 c265 c215 c165 c115 c63 c11
  have c3621 := derive57_3621 z c3614 c3613 c3313 c3615 c3607 c3608 c3612 c634 c3611 c683 c483 c446 c3616 c384 c333 c394 c435 c3499 c3546 c3551 c3553 c491 c425 c281 c329 c243 c239 c596 c544 c231 c2858 c3077 c189 c641 c585 c181 c131 c146 c139 c694 c746 c2915 c79 c86 c37 c791 c844 c34 c2833 c3554 c3131 c892 c2796 c2787 c3555 c2741 c2734 c2683 c24 c2775 c2695 c2646 c3324 c2591 c3121 c2492 c2441 c3620 c625 c575 c478 c529 c473 c524 c368 c372 c323 c422 c409 c359 c273 c3325 c465 c316 c223 c19 c510 c260 c3326 c571 c559 c209 c2637 c622 c615 c166 c2533 c678 c668 c660 c110 c736 c726 c717 c709 c57 c833 c775 c769 c765 c12 c2810 c2942 c827 c824 c810 c2820 c2759 c2770 c885 c882 c874 c859 c2716 c2727 c2723 c984 c932 c924 c915 c2670 c2660 c2968 c2626 c1033 c974 c980 c960 c2620 c2566 c2572 c2575 c1030 c1021 c1009 c3587 c2510 c2529 c2518 c2476 c1086 c1075 c1072 c1065 c2434 c2383 c2459 c2467 c2425 c1134 c1128 c1118 c1110 c2395 c2346 c2419 c2416 c2373 c1183 c3048 c1225 c1167 c1159 c2377 c2360 c2323 c1236 c1215 c1219 c2331 c2335 c2309 c2273 c1284 c1333 c1271 c1260 c1277 c2288 c2281 c2266 c2230 c2223 c1324 c1330 c1309 c2234 c2210 c2176 c2125 c1386 c1376 c1365 c1372 c2183 c2170 c2159 c2137 c1434 c1425 c1410 c1459 c1418 c2116 c2122 c2084 c1483 c1467 c1478 c2060 c2079 c2068 c2033 c1515 c1536 c1526 c1519 c2009 c2026 c2017 c1987 c1571 c1584 c1633 c1575 c1624 c1969 c1975 c1966 c1934 c1627 c1674 c1923 c1910 c1859 c3585 c1682 c1724 c1822
  have c3622 := derive57_3622 z c3613 c3614 c3615 c3313 c3505 c3608 c3612 c3621 c533 c633 c3018 c484 c393 c390 c445 c334 c3101 c546 c283 c240 c592 c243 c184 c641 c693 c2858 c3077 c133 c144 c88 c3091 c689 c745 c38 c30 c2833 c795 c783 c2841 c2790 c2793 c846 c839 c2744 c2734 c2683 c892 c941 c884 c2694 c2640 c2646 c933 c989 c2584 c2533 c2592 c993 c1034 c2493 c2541 c1045 c1083 c1095 c1139 c2447 c2490 c1146 c1184 c2434 c2383 c1192 c1233 c2394 c2346 c2340 c1241 c1289 c1293 c2292 c2284 c2233 c1334 c1345 c2241 c2193 c1395 c1383 c2190 c2147 c1446 c1439 c2134 c2083 c1492 c1484 c2094 c2040 c1541 c1533 c3575 c1593 c1589 c1645
  have c3623 := derive57_3623 z c3607 c3622 c3614 c3551 c436 c389 c382 c336
  have c3624 := derive57_3624 z c3622 c534 c583
  have c3625 := derive57_3625 z c3622 c532 c486 c476 c3623 c425
  have c3626 := derive57_3626 z c575 c3625
  have c3627 := derive57_3627 z c3622 c3505 c3614 c3626 c582 c531 c540 c3101 c491 c488 c445
  have c3628 := derive57_3628 z c3622 c3614 c3607 c3608 c3624 c3626 c3627 c526 c537 c486 c590 c446 c543
  have c3630 := derive57_3630 z c3505 c3614 c3101 c491 c488 c445
  have c3631 := derive57_3631 z c3607 c3614 c3622 c489 c446
  have c3632 := derive57_3632 z c3608 c3622 c3624 c3628 c3631 c543 c590 c537 c540 c576 c531 c3630
  have c3633 := derive57_3633 z c3614 c3313 c389 c288 c336 c3507
  have c3634 := derive57_3634 z c3607 c3615 c3608 c3313 c3633 c384 c333 c285 c282 c243 c239 c2858 c3077 c189 c146 c139 c37 c3315 c3131 c2843
  have c3635 := derive57_3635 z c432 c376 c325 c3634
  have c3636 := derive57_3636 z c3635 c425 c3623
  have c3637 := derive57_3637 z c488 c3636
  have c3638 := derive57_3638 z c3622 c3607 c3631 c3637 c434 c383 c486 c426 c375 c332 c3440 c3553
  have c3639 := derive57_3639 z c3622 c3313 c3615 c3638 c3631 c3637 c434 c383 c376 c325 c337 c288 c3227 c233 c2857 c192 c3443 c3126 c93 c226 c138 c175
  have c3640 := derive57_3640 z c3607 c3622 c3637 c434 c383 c3639 c3551 c3316 c3440 c233 c326 c3443 c275
  have c3641 := derive57_3641 z c3631 c3640
  have c3642 := derive57_3642 z c3641 c3622 c534
  have c3643 := derive57_3643 z c233 c3443
  have c3644 := derive57_3644 z c3614 c3622 c284 c3316 c434 c389
  have c3645 := derive57_3645 z c3607 c3615 c3551 c3644 c3227 c283 c233 c3643 c2857 c192 c3126 c93 c138 c175 c226 c3240 c331
  have c3646 := derive57_3646 z c3615 c3645 c3622 c3613 c3614 c3642 c3632 c3607 c3505 c3608 c3644 c3227 c283 c233 c3643 c2857 c192 c3126 c43 c93 c138 c134 c175 c126 c87 c3240 c73 c35 c376 c3218 c3440 c28 c2846 c2839 c481 c434 c393 c2826 c2775 c2792 c2741 c526 c446 c492 c2786 c2738 c2732 c575 c541 c594 c2695 c2684 c2676 c2625 c631 c635 c642 c2642 c2633 c2585 c687 c676 c725 c693 c2591 c2582 c2543 c2539 c743 c740 c781 c2526 c2489 c2496 c3103 c790 c826 c875 c837 c2475 c2442 c846 c887 c931 c896 c2432 c2438 c2391 c941 c2958 c938 c2376 c2384 c1025 c994 c984 c2325 c2345 c2333 c1042 c1033 c2285 c2292 c2282 c1091 c1085 c1081 c2243 c2236 c2226 c2175 c1143 c3030 c1126 c2189 c2193 c2132 c1190 c1196 c1175 c2147 c3265 c2076 c2025 c1242 c1238 c1231 c2096 c2089 c2036 c1982 c1291 c1284 c1333 c1276 c2042 c1926 c1875 c1344 c1325 c1991 c1988 c1392 c1385 c1381 c1934 c1883 c1945 c1441 c1437 c1832 c1892 c1841 c1493 c1490 c1776 c1835 c1548 c1540 c1725 c1789 c1590 c1746 c1688
  have c3647 := derive57_3647 z c3646 c3546
  have c3648 := derive57_3648 z c3646 c3607 c3553
  have c3652 := derive57_3652 z c3648 c3647 c3313 c288
  have c3657 := derive57_3657 z c3652 c3646 c334
  have c3658 := derive57_3658 z c3652 c3646 c3216
  have c3662 := derive57_3662 z c3657 c3622 c3658 c436
  have c3664 := derive57_3664 z c3658 c3641 c3622 c487
  have c3665 := derive57_3665 z c3658 c3664 c3645 c3662 c431
  exact c3665
