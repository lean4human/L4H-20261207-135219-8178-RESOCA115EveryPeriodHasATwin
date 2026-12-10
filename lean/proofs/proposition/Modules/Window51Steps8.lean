import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_3535 (z : ℕ → Bool)
    (c3529 : (z 174 = true))
    (c3522 : ¬ (z 173 = true))
    (c3521 : (z 225 = true))
    (c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true))
    : ¬ (z 175 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit174 : (z 174 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3529
  have unit173 : ¬ (z 173 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3522
  have unit225 : (z 225 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3521
  simpa [unit173, unit174, unit225, negated] using c1031

theorem derive51_3536 (z : ℕ → Bool)
    (c3530 : (z 240 = true))
    (c3526 : (z 189 = true))
    (c3518 : ¬ (z 190 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 188 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit240 : (z 240 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3530
  have unit189 : (z 189 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3526
  have unit190 : ¬ (z 190 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3518
  simpa [unit190, unit189, unit240, negated] using c1782

theorem derive51_3537 (z : ℕ → Bool)
    (c3531 : (z 290 = true))
    (c3525 : ¬ (z 291 = true))
    (c3532 : ¬ (z 239 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 289 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3531
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3525
  have unit239 : ¬ (z 239 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3532
  simpa [unit239, unit291, unit290, negated] using c1745

theorem derive51_3538 (z : ℕ → Bool)
    (c3532 : ¬ (z 239 = true))
    (c3530 : (z 240 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    : ¬ (z 238 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit239 : ¬ (z 239 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3532
  have unit240 : (z 240 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3530
  simpa [unit239, negated, unit240] using c1734

theorem derive51_3539 (z : ℕ → Bool)
    (c3535 : ¬ (z 175 = true))
    (c3521 : (z 225 = true))
    (c3534 : (z 226 = true))
    (c1087 : (z 175 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    : (z 227 = true) := by
  by_contra negated
  have unit175 : ¬ (z 175 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3535
  have unit225 : (z 225 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3521
  have unit226 : (z 226 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3534
  simpa [unit175, negated, unit226, unit225] using c1087

theorem derive51_3540 (z : ℕ → Bool)
    (c3535 : ¬ (z 175 = true))
    (c3529 : (z 174 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 176 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit175 : ¬ (z 175 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3535
  have unit174 : (z 174 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3529
  simpa [unit175, unit174, negated] using c1076

theorem derive51_3541 (z : ℕ → Bool)
    (c3536 : ¬ (z 188 = true))
    (c3518 : ¬ (z 190 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    : ¬ (z 187 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit188 : ¬ (z 188 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3536
  have unit190 : ¬ (z 190 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3518
  simpa [unit188, negated, unit190] using c3028

theorem derive51_3542 (z : ℕ → Bool)
    (c3536 : ¬ (z 188 = true))
    (c3541 : ¬ (z 187 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    : (z 186 = true) := by
  by_contra negated
  have unit188 : ¬ (z 188 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3536
  have unit187 : ¬ (z 187 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3541
  simpa [unit187, negated, unit188] using c1675

theorem derive51_3543 (z : ℕ → Bool)
    (c3537 : ¬ (z 289 = true))
    (c3531 : (z 290 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    : ¬ (z 288 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit289 : ¬ (z 289 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3537
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3531
  simpa [unit289, negated, unit290] using c1692

theorem derive51_3544 (z : ℕ → Bool)
    (c3538 : ¬ (z 238 = true))
    (c3532 : ¬ (z 239 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    : (z 237 = true) := by
  by_contra negated
  have unit238 : ¬ (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3538
  have unit239 : ¬ (z 239 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3532
  simpa [unit238, negated, unit239] using c1683

theorem derive51_3545 (z : ℕ → Bool)
    (c3539 : (z 227 = true))
    (c3352 : ¬ (z 308 = true))
    (c3528 : ¬ (z 277 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    : (z 279 = true) := by
  by_contra negated
  have unit227 : (z 227 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3539
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit277 : ¬ (z 277 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3528
  simpa [unit308, unit277, negated, unit227] using c1143

theorem derive51_3546 (z : ℕ → Bool)
    (c3539 : (z 227 = true))
    (c3534 : (z 226 = true))
    (c3533 : (z 278 = true))
    (c1140 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 226 = true))
    : (z 228 = true) := by
  by_contra negated
  have unit227 : (z 227 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3539
  have unit226 : (z 226 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3534
  have unit278 : (z 278 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3533
  simpa [negated, unit227, unit278, unit226] using c1140

theorem derive51_3547 (z : ℕ → Bool)
    (c3540 : ¬ (z 176 = true))
    (c3535 : ¬ (z 175 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    : (z 177 = true) := by
  by_contra negated
  have unit176 : ¬ (z 176 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3540
  have unit175 : ¬ (z 175 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3535
  simpa [unit176, unit175, negated] using c1125

theorem derive51_3549 (z : ℕ → Bool)
    (c3542 : (z 186 = true))
    (c3538 : ¬ (z 238 = true))
    (c3543 : ¬ (z 288 = true))
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    : (z 236 = true) := by
  by_contra negated
  have unit186 : (z 186 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3542
  have unit238 : ¬ (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3538
  have unit288 : ¬ (z 288 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3543
  simpa [unit288, negated, unit238, unit186] using c1635

theorem derive51_3550 (z : ℕ → Bool)
    (c3543 : ¬ (z 288 = true))
    (c3537 : ¬ (z 289 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : (z 287 = true) := by
  by_contra negated
  have unit288 : ¬ (z 288 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3543
  have unit289 : ¬ (z 289 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3537
  simpa [unit288, negated, unit289] using c1641

theorem derive51_3552 (z : ℕ → Bool)
    (c3546 : (z 228 = true))
    (c3545 : (z 279 = true))
    (c3539 : (z 227 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    : (z 229 = true) := by
  by_contra negated
  have unit228 : (z 228 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3546
  have unit279 : (z 279 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3545
  have unit227 : (z 227 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3539
  simpa [negated, unit228, unit279, unit227] using c1190

theorem derive51_3553 (z : ℕ → Bool)
    (c3547 : (z 177 = true))
    (c3540 : ¬ (z 176 = true))
    (c3546 : (z 228 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    : ¬ (z 178 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit177 : (z 177 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3547
  have unit176 : ¬ (z 176 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3540
  have unit228 : (z 228 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3546
  simpa [unit176, unit177, unit228, negated] using c1181

theorem derive51_3555 (z : ℕ → Bool)
    (c3549 : (z 236 = true))
    (c3352 : ¬ (z 308 = true))
    (c3543 : ¬ (z 288 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    : (z 286 = true) := by
  by_contra negated
  have unit236 : (z 236 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3549
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit288 : ¬ (z 288 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3543
  simpa [unit308, negated, unit288, unit236] using c1593

theorem derive51_3556 (z : ℕ → Bool)
    (c3549 : (z 236 = true))
    (c3544 : (z 237 = true))
    (c3550 : (z 287 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    : (z 235 = true) := by
  by_contra negated
  have unit236 : (z 236 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3549
  have unit237 : (z 237 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3544
  have unit287 : (z 287 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3550
  simpa [negated, unit236, unit287, unit237] using c1589

theorem derive51_3558 (z : ℕ → Bool)
    (c3553 : ¬ (z 178 = true))
    (c3552 : (z 229 = true))
    (c3546 : (z 228 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    : (z 230 = true) := by
  by_contra negated
  have unit178 : ¬ (z 178 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3553
  have unit229 : (z 229 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3552
  have unit228 : (z 228 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3546
  simpa [unit178, negated, unit229, unit228] using c1237

theorem derive51_3563 (z : ℕ → Bool)
    (c3555 : (z 286 = true))
    (c3550 : (z 287 = true))
    (c3549 : (z 236 = true))
    (c3544 : (z 237 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c2822 : ¬ (z 287 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 282 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    : (z 282 = true) := by
  by_contra negated
  have unit286 : (z 286 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3555
  have unit287 : (z 287 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3550
  have unit236 : (z 236 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3549
  have unit237 : (z 237 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3544
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  simpa [unit287, unit237, unit286, unit236, negated, unit309, unit308, unit307] using c2822

theorem derive51_3564 (z : ℕ → Bool)
    (c3555 : (z 286 = true))
    (c3556 : (z 235 = true))
    (c3549 : (z 236 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    : (z 234 = true) := by
  by_contra negated
  have unit286 : (z 286 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3555
  have unit235 : (z 235 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3556
  have unit236 : (z 236 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3549
  simpa [negated, unit235, unit286, unit236] using c1539

theorem derive51_3567 (z : ℕ → Bool)
    (c3563 : (z 282 = true))
    (c3558 : (z 230 = true))
    (c3520 : ¬ (z 224 = true))
    (c3528 : ¬ (z 277 = true))
    (c3533 : (z 278 = true))
    (c3545 : (z 279 = true))
    (c3546 : (z 228 = true))
    (c3353 : ¬ (z 309 = true))
    (c2942 : ¬ (z 230 = true) ∨ ¬ (z 279 = true) ∨ (z 283 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    : (z 283 = true) := by
  by_contra negated
  have unit282 : (z 282 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3563
  have unit230 : (z 230 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3558
  have unit224 : ¬ (z 224 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3520
  have unit277 : ¬ (z 277 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3528
  have unit278 : (z 278 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3533
  have unit279 : (z 279 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3545
  have unit228 : (z 228 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3546
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  simpa [unit230, unit279, negated, unit228, unit282, unit278, unit277, unit224, unit309] using c2942

theorem derive51_3568 (z : ℕ → Bool)
    (c3564 : (z 234 = true))
    (c3555 : (z 286 = true))
    (c3353 : ¬ (z 309 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    : ¬ (z 284 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit234 : (z 234 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3564
  have unit286 : (z 286 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3555
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  simpa [unit309, unit234, negated, unit286] using c1496

theorem derive51_3572 (z : ℕ → Bool)
    (c3568 : ¬ (z 284 = true))
    (c3567 : (z 283 = true))
    (c3321 : (z 307 = true))
    (c3563 : (z 282 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    : False := by
  have unit284 : ¬ (z 284 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3568
  have unit283 : (z 283 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3567
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit282 : (z 282 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3563
  simpa [unit284, unit283, unit307, unit282] using c1398
