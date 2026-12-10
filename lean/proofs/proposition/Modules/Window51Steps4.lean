import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_3004 (z : ℕ → Bool)
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : ¬ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 238 = true) ∨ (z 184 = true) ∨ (z 187 = true) ∨ (z 291 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1, neg0] using c1642
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg8, unit289, neg5] using c1743
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg4, unit239, neg2] using c1687
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, neg2] using c1634
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, neg1, neg0] using c1595
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg3, unit236, unit235] using c1537
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg7, unit235, neg0] using c1546
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  simpa [unit233, unit285, unit284, neg6] using c1445

theorem derive51_3005 (z : ℕ → Bool)
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    : ¬ (z 239 = true) ∨ ¬ (z 188 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg2, neg0, neg3] using c1788
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg3] using c1784
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, neg1] using c1776
  simpa [unit190, neg4, neg3, unit240] using c1837

theorem derive51_3006 (z : ℕ → Bool)
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c3005 : ¬ (z 239 = true) ∨ ¬ (z 188 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c2973 : ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c3004 : ¬ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 238 = true) ∨ (z 184 = true) ∨ (z 187 = true) ∨ (z 291 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2985 : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : (z 186 = true) ∨ (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit185 : (z 185 = true) := by
    simpa [neg0, neg1] using c1625
  have unit188 : (z 188 = true) := by
    simpa [neg1, neg0] using c1675
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit188, neg3, neg4, neg5] using c3005
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, neg3, neg2] using c1745
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, neg4, neg5, neg6, neg7, neg8] using c2973
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, neg2] using c1692
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit184 : (z 184 = true) := by
    simpa [unit287, unit288, unit238, neg1, neg3, neg9, neg10, neg11] using c3004
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg1, unit239, unit238] using c1687
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, unit185, unit184] using c1582
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg10, unit235, unit287] using c1546
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit235, unit236, neg1] using c2985
  simpa [unit233, unit285, unit284, neg9] using c1445

theorem derive51_3007 (z : ℕ → Bool)
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c3006 : (z 186 = true) ∨ (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2700 : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c2973 : ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c3004 : ¬ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 238 = true) ∨ (z 184 = true) ∨ (z 187 = true) ∨ (z 291 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    : (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit241 : (z 241 = true) := by
    simpa [neg3, neg4] using c1883
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg1, neg2, unit241, neg3, neg6, neg7, neg8, neg9, neg10, neg11] using c3006
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg0, unit186] using c1676
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg0] using c1725
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg2, unit189, unit241] using c1788
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit241, neg3, neg6, neg7, neg8] using c2700
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c1826
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, neg2, neg1] using c1745
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit241, neg3, neg6, neg7, neg8] using c2973
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg4, unit191, neg7] using c1927
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, neg1] using c1692
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit240, unit188, unit190] using c1777
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, neg5] using c1918
  have unit184 : (z 184 = true) := by
    simpa [unit287, unit288, unit238, neg0, neg2, neg9, neg10, neg11] using c3004
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit288, unit186, unit238] using c1638
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1867
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit186] using c1576
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit236, unit184, unit186] using c1580
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1768
  have unit135 : (z 135 = true) := by
    simpa [neg0, unit186, unit185] using c1629
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  simpa [unit134, unit135, unit186, unit136] using c1623

theorem derive51_3008 (z : ℕ → Bool)
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c2973 : ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1685 : (z 289 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1631 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 187 = true))
    (c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2979 : ¬ (z 187 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 239 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    : (z 239 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit290 : (z 290 = true) := by
    simpa [neg3, neg4] using c1791
  have unit241 : (z 241 = true) := by
    simpa [neg5, neg6] using c1883
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0, neg3, unit290] using c1745
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, unit241, neg5, neg7, neg8, neg9] using c2973
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit237 : (z 237 = true) := by
    simpa [unit289, neg0, neg2] using c1685
  have unit238 : (z 238 = true) := by
    simpa [neg0, unit240] using c1733
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg4, unit240, neg5] using c1835
  have unit185 : (z 185 = true) := by
    simpa [neg1, unit237, neg2] using c1631
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit288, neg1, unit238] using c1638
  have unit188 : (z 188 = true) := by
    simpa [neg2, unit238, neg1] using c1682
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c1584
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : (z 233 = true) := by
    simpa [unit285, unit284, neg10] using c1445
  have unit183 : (z 183 = true) := by
    simpa [unit235, unit234, unit233] using c1487
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit235, unit183, unit185] using c1530
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit185] using c1526
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit236, unit184, neg1] using c1580
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c1567
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, neg1] using c1623
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1668
  have unit189 : (z 189 = true) := by
    simpa [unit137, unit188, neg2] using c1729
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c1826
  have unit141 : (z 141 = true) := by
    simpa [neg2, unit189, unit190, neg0] using c2979
  simpa [neg6, unit191, neg8, unit141] using c1927

theorem derive51_3009 (z : ℕ → Bool)
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c3008 : (z 239 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c3005 : ¬ (z 239 = true) ∨ ¬ (z 188 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true))
    (c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit241 : (z 241 = true) := by
    simpa [neg4, neg5] using c1883
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9] using c3008
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit241] using c1784
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit239, neg2, unit241, neg4] using c3005
  have unit238 : (z 238 = true) := by
    simpa [unit188, unit239, unit240] using c1736
  simpa [unit188, neg1, unit238, neg0] using c1682

theorem derive51_3010 (z : ℕ → Bool)
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    : ¬ (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg1, neg0, neg2] using c1788
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg2] using c1784
  have unit190 : (z 190 = true) := by
    simpa [neg3, neg2, unit240] using c1837
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg4] using c1876
  simpa [unit189, unit190, neg2, unit191] using c1831

theorem derive51_3011 (z : ℕ → Bool)
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c3003 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ (z 98 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c3007 : (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c3009 : ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true))
    (c3010 : ¬ (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true))
    (c2973 : ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    : ¬ (z 145 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 146 = true) ∨ (z 98 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit95 : (z 95 = true) := by
    simpa [neg9, neg2, neg0] using c2171
  have unit96 : (z 96 = true) := by
    simpa [unit95, neg3] using c3003
  have unit94 : (z 94 = true) := by
    simpa [unit95, neg2, unit96] using c2165
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg10, unit94, neg2] using c2122
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, neg10, neg8] using c2079
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, neg0] using c2068
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, neg8] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, neg7, neg6] using c1987
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg5, unit192, neg6] using c1938
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, neg5, neg4] using c1895
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, neg4] using c1842
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit187 : (z 187 = true) := by
    simpa [unit290, unit291, unit242, unit243, unit142, unit192, unit193, unit144, neg1, neg11, neg12] using c3007
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit291, unit292, unit242, unit243, unit192, unit193, unit144, neg1] using c3009
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit241, unit242, unit192] using c3010
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit241, unit242, unit192, unit193, unit144] using c2973
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit292, unit240, unit242] using c1835
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit238] using c1681
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c1726
  simpa [unit189, unit188, unit190] using c1775

theorem derive51_3012 (z : ℕ → Bool)
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c3011 : ¬ (z 145 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 146 = true) ∨ (z 98 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2992 : ¬ (z 141 = true) ∨ (z 193 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2979 : ¬ (z 187 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 239 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c3006 : (z 186 = true) ∨ (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2985 : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : ¬ (z 283 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit146 : (z 146 = true) := by
    simpa [neg7, neg2] using c2217
  have unit195 : (z 195 = true) := by
    simpa [neg8, neg9] using c2125
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg0, unit146, neg1, neg3, neg4, neg5, neg6, unit195, neg7, neg8, neg10, neg11] using c3011
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, neg8, unit195] using c2079
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, neg6, neg5] using c1987
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit193, unit145, unit146, neg2, neg9] using c2992
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg4, unit192, neg5] using c1938
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, unit193, unit192] using c1929
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, neg4, neg3] using c1895
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, neg3] using c1842
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit141, unit189, unit190, unit239] using c2979
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit290, unit291, unit241, unit242, unit192, unit193, unit144, neg0, neg10, neg11] using c3006
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg10, unit238, unit290] using c1696
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit288, unit186, unit238] using c1638
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg10, unit235, unit287] using c1546
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit235, unit236, unit187] using c2985
  simpa [unit233, unit285, unit284, neg0] using c1445

theorem derive51_3013 (z : ℕ → Bool)
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    : (z 136 = true) ∨ ¬ (z 135 = true) ∨ (z 138 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, neg1] using c1668
  simpa [unit137, neg0, neg2] using c1717

theorem derive51_3014 (z : ℕ → Bool)
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2989 : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    : ¬ (z 226 = true) ∨ ¬ (z 173 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg5, neg4, neg0] using c1038
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg0, neg3, neg5, neg4] using c2989
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, neg1, neg4] using c982
  simpa [unit171, neg2, unit172] using c875

theorem derive51_3015 (z : ℕ → Bool)
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2995 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 308 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c3014 : ¬ (z 226 = true) ∨ ¬ (z 173 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 276 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c928 : (z 121 = true) ∨ (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2990 : ¬ (z 225 = true) ∨ (z 226 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    : ¬ (z 281 = true) ∨ (z 167 = true) ∨ (z 170 = true) ∨ (z 219 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit277 : (z 277 = true) := by
    simpa [neg7, neg6] using c1041
  have unit225 : (z 225 = true) := by
    simpa [neg0, neg6, neg4, neg7, neg5, neg8] using c2995
  have unit173 : (z 173 = true) := by
    simpa [neg4, neg5, unit225] using c986
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit173, neg2, neg4, neg5, neg7] using c3014
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, neg7, unit277] using c1094
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit174 : (z 174 = true) := by
    simpa [unit226, unit225, neg5] using c1037
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg5, unit174] using c981
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit280, neg0] using c1244
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit228, unit229] using c1186
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit227, unit175, unit177] using c1130
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit177] using c1126
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit226, unit174, unit176] using c1080
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit125] using c1067
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit124, unit123, unit174] using c1024
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, unit123] using c968
  have unit171 : (z 171 = true) := by
    simpa [unit121, unit172, unit173] using c928
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c917
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg2, unit171] using c826
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit225, unit226, unit171, neg2, neg4, neg5] using c2990
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit119, unit120] using c818
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg3, neg1, unit169] using c727
  simpa [unit118, unit117, unit119] using c767

theorem derive51_3016 (z : ℕ → Bool)
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1198 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 278 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    : (z 281 = true) ∨ ¬ (z 277 = true) ∨ (z 283 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit282 : (z 282 = true) := by
    simpa [neg0, neg2] using c1341
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg0, unit282] using c1292
  have unit279 : (z 279 = true) := by
    simpa [unit280, neg0] using c1241
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit280, unit279, neg3] using c1198
  simpa [unit278, neg1, unit279] using c1142

theorem derive51_3017 (z : ℕ → Bool)
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c3015 : ¬ (z 281 = true) ∨ (z 167 = true) ∨ (z 170 = true) ∨ (z 219 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 308 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    : ¬ (z 224 = true) ∨ (z 223 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ (z 167 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg1, neg0] using c934
  have unit170 : (z 170 = true) := by
    simpa [neg2, neg8, neg7, neg1, neg0, neg3, neg4, neg9] using c3015
  simpa [neg5, neg6, unit222, unit170] using c835

theorem derive51_3018 (z : ℕ → Bool)
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3016 : (z 281 = true) ∨ ¬ (z 277 = true) ∨ (z 283 = true) ∨ ¬ (z 309 = true))
    (c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true))
    (c3017 : ¬ (z 224 = true) ∨ (z 223 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ (z 167 = true) ∨ (z 308 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2974 : (z 223 = true) ∨ (z 224 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true))
    (c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c780 : (z 220 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    : (z 275 = true) ∨ (z 276 = true) ∨ (z 273 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ (z 283 = true) ∨ ¬ (z 115 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit221 : (z 221 = true) := by
    simpa [neg4, neg5] using c783
  have unit277 : (z 277 = true) := by
    simpa [neg1, neg0] using c1041
  have unit281 : (z 281 = true) := by
    simpa [unit277, neg8, neg12] using c3016
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg10, neg2, neg0] using c943
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit281, neg0, neg1, neg3, neg4, neg5, neg7, neg11] using c3017
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c933
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit223, unit224, unit221, neg4, neg6, neg7] using c2974
  have unit170 : (z 170 = true) := by
    simpa [neg4, unit221, unit222] using c836
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, neg9] using c668
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg4, neg6, unit170] using c780
  simpa [unit117, unit116, unit118] using c717

theorem derive51_3019 (z : ℕ → Bool)
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2319 : (z 200 = true) ∨ (z 148 = true) ∨ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c3000 : (z 57 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 103 = true))
    (c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true))
    (c3001 : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c3002 : ¬ (z 113 = true) ∨ (z 114 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c3012 : ¬ (z 283 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c738 : (z 270 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c3018 : (z 275 = true) ∨ (z 276 = true) ∨ (z 273 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ (z 283 = true) ∨ ¬ (z 115 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg21, neg22] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, neg21] using c417
  have unit149 : (z 149 = true) := by
    simpa [neg0, neg8] using c2317
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg9, neg0, neg8] using c2319
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg8, unit149] using c2368
  have unit101 : (z 101 = true) := by
    simpa [unit151, neg24, neg25] using c2470
  have unit57 : (z 57 = true) := by
    simpa [unit101, neg19, neg20, neg23] using c3000
  have unit59 : (z 59 = true) := by
    simpa [neg20, neg22, unit57] using c316
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, neg14, unit112, unit111] using c3001
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, neg14, neg13] using c578
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit98, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg18, unit112, unit111] using c3002
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit98, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg15, neg16] using c3012
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, neg13] using c626
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, neg12, neg18] using c686
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg11, unit168, neg18] using c738
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, neg11, neg10] using c794
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg10] using c842
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  simpa [unit275, unit276, unit273, unit272, unit220, unit219, unit168, unit167, unit283, unit115, neg15, neg16, neg17] using c3018

theorem derive51_3020 (z : ℕ → Bool)
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3016 : (z 281 = true) ∨ ¬ (z 277 = true) ∨ (z 283 = true) ∨ ¬ (z 309 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c3017 : ¬ (z 224 = true) ∨ (z 223 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ (z 167 = true) ∨ (z 308 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c3018 : (z 275 = true) ∨ (z 276 = true) ∨ (z 273 = true) ∨ (z 272 = true) ∨ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ (z 283 = true) ∨ ¬ (z 115 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2974 : (z 223 = true) ∨ (z 224 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    : (z 166 = true) ∨ (z 219 = true) ∨ (z 167 = true) ∨ (z 283 = true) ∨ (z 220 = true) ∨ (z 223 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit277 : (z 277 = true) := by
    simpa [neg7, neg6] using c1041
  have unit281 : (z 281 = true) := by
    simpa [unit277, neg3, neg12] using c3016
  have unit274 : (z 274 = true) := by
    simpa [neg6, neg7] using c991
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg5, neg6, unit274] using c945
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg5, unit281, neg6, neg7, unit272, neg4, neg1, neg2, neg11] using c3017
  have unit221 : (z 221 = true) := by
    simpa [neg4, neg1] using c783
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg8, neg9, neg0] using c577
  have unit168 : (z 168 = true) := by
    simpa [neg2, neg0] using c675
  have unit115 : ¬ (z 115 = true) := by
    simpa [neg6, neg7, unit273, unit272, neg4, neg1, unit168, neg2, neg3, neg10, neg11, neg12] using c3018
  have unit116 : ¬ (z 116 = true) := by
    simpa [neg5, unit224, unit221, neg4, unit168, neg2] using c2974
  simpa [unit115, unit114, unit116] using c617

theorem derive51_3021 (z : ℕ → Bool)
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2650 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true))
    : (z 101 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit151 : (z 151 = true) := by
    simpa [neg0, neg5, neg6] using c2470
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg3, unit151] using c2368
  have unit100 : (z 100 = true) := by
    simpa [neg3, unit151, neg5] using c2420
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg0, unit100, unit151] using c2416
  simpa [unit99, unit100, neg2, unit149, neg4, neg1] using c2650

theorem derive51_3028 (z : ℕ → Bool)
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg0, neg1] using c1726
  simpa [unit189, neg0, neg2] using c1775

theorem derive51_3032 (z : ℕ → Bool)
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg0, neg1] using c1876
  have unit193 : (z 193 = true) := by
    simpa [unit192, neg0] using c1925
  have unit194 : (z 194 = true) := by
    simpa [unit193, neg3] using c2026
  simpa [unit192, unit193, neg2, unit194] using c1981

theorem derive51_3035 (z : ℕ → Bool)
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 242 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg3, neg0, neg4] using c1938
  simpa [unit192, neg1, neg0, neg2] using c1882

theorem derive51_3036 (z : ℕ → Bool)
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c1972 : (z 193 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg0, neg1] using c1926
  have unit140 : (z 140 = true) := by
    simpa [neg0, neg1, neg2] using c1879
  have unit194 : (z 194 = true) := by
    simpa [unit193, neg0] using c1975
  have unit144 : (z 144 = true) := by
    simpa [neg7, neg6, unit194] using c2079
  have unit143 : (z 143 = true) := by
    simpa [unit193, unit194, neg6] using c2028
  have unit94 : (z 94 = true) := by
    simpa [neg5, neg4, unit144] using c2121
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit95 : (z 95 = true) := by
    simpa [unit94, neg3] using c2160
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit142] using c1918
  have unit93 : (z 93 = true) := by
    simpa [unit94, neg4, unit95] using c2115
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit193, unit141, unit143] using c1972
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  simpa [unit91, unit92, unit143, unit93] using c2015

theorem derive51_3037 (z : ℕ → Bool)
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    : (z 193 = true) ∨ (z 140 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ (z 246 = true) ∨ (z 196 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit141 : (z 141 = true) := by
    simpa [neg0, neg2, neg3] using c1929
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg0, neg2] using c1976
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg1, unit141, neg2] using c1923
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg4, unit194, neg5] using c2077
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1968
  simpa [unit143, unit142, unit144] using c2017

theorem derive51_3038 (z : ℕ → Bool)
    (c2030 : (z 245 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    : ¬ (z 193 = true) ∨ ¬ (z 145 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit143 : ¬ (z 143 = true) := by
    simpa [neg2, neg0, neg3] using c2030
  have unit194 : (z 194 = true) := by
    simpa [neg0, neg3] using c2026
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, neg3, neg1] using c2073
  simpa [unit144, neg4, neg3, unit194] using c2079

theorem derive51_3039 (z : ℕ → Bool)
    (c3032 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true))
    (c3036 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c3037 : (z 193 = true) ∨ (z 140 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ (z 246 = true) ∨ (z 196 = true))
    : ¬ (z 190 = true) ∨ (z 242 = true) ∨ (z 193 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true) ∨ (z 246 = true) ∨ (z 196 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit191 : (z 191 = true) := by
    simpa [neg0, neg6, neg7] using c3032
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg0, neg3, neg4, neg5, neg7, neg9] using c3036
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg1, neg0, unit192] using c1880
  simpa [neg2, unit140, unit192, unit191, neg8, neg9] using c3037

theorem derive51_3040 (z : ℕ → Bool)
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c3007 : (z 187 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c3009 : ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) ∨ ¬ (z 283 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 192 = true) ∨ ¬ (z 283 = true) ∨ (z 190 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ ¬ (z 145 = true) ∨ (z 246 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit241 : (z 241 = true) := by
    simpa [neg5, neg6] using c1883
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg2, neg5, unit241] using c1837
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit290 : (z 290 = true) := by
    simpa [neg3, neg4] using c1791
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg7, neg0] using c1976
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg9, unit194, neg10] using c2077
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, neg8] using c2068
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit187 : (z 187 = true) := by
    simpa [unit290, neg3, neg5, neg6, unit142, neg0, neg7, unit144, neg1, neg11, neg12] using c3007
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg2] using c3028
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, neg3, neg4, neg5, neg6, neg0, neg7, unit144, neg1] using c3009
  simpa [unit186, unit187, unit238, unit188] using c1681

theorem derive51_3041 (z : ℕ → Bool)
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1772 : (z 189 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1821 : (z 88 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true))
    (c1815 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 89 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    : ¬ (z 137 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 90 = true) ∨ (z 189 = true) ∨ (z 140 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit138 : (z 138 = true) := by
    simpa [neg0, neg1] using c1768
  have unit87 : ¬ (z 87 = true) := by
    simpa [neg3, neg0, neg1] using c1772
  have unit88 : (z 88 = true) := by
    simpa [neg4, neg1, unit138] using c1821
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, neg1] using c1815
  simpa [unit89, unit88, neg2] using c1860

theorem derive51_3042 (z : ℕ → Bool)
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c3040 : ¬ (z 192 = true) ∨ ¬ (z 283 = true) ∨ (z 190 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ ¬ (z 145 = true) ∨ (z 246 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1972 : (z 193 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c3041 : ¬ (z 137 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 90 = true) ∨ (z 189 = true) ∨ (z 140 = true))
    (c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2985 : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : ¬ (z 283 = true) ∨ (z 190 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 195 = true) ∨ (z 246 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit290 : (z 290 = true) := by
    simpa [neg2, neg3] using c1791
  have unit241 : (z 241 = true) := by
    simpa [neg4, neg5] using c1883
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg1, neg4, unit241] using c1837
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg13, unit238, unit290] using c1696
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, neg2, unit290] using c1745
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg8, neg11, neg12, neg13, neg14] using c3040
  have unit191 : (z 191 = true) := by
    simpa [neg1, unit192] using c1875
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg4, neg1, unit192] using c1877
  have unit194 : (z 194 = true) := by
    simpa [neg6, unit192] using c1975
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg1, unit191] using c1826
  have unit144 : (z 144 = true) := by
    simpa [neg12, neg10, unit194] using c2079
  have unit143 : (z 143 = true) := by
    simpa [neg6, unit194, neg10] using c2028
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg1] using c1775
  have unit94 : (z 94 = true) := by
    simpa [neg9, neg8, unit144] using c2121
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit95 : (z 95 = true) := by
    simpa [unit94, neg7] using c2160
  have unit93 : (z 93 = true) := by
    simpa [unit94, neg8, unit95] using c2115
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit142, unit92] using c1965
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg6, unit91, unit143] using c1972
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1867
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit90, unit189, unit140] using c3041
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit137, unit189, unit188] using c1729
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg13, unit235, unit287] using c1546
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit235, unit236, unit187] using c2985
  simpa [unit233, unit285, unit284, neg0] using c1445

theorem derive51_3044 (z : ℕ → Bool)
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3019 : (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c3021 : (z 101 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c3000 : (z 57 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 103 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true))
    (c2321 : (z 98 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c2270 : (z 97 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true))
    (c3001 : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c2265 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 98 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c3038 : ¬ (z 193 = true) ∨ ¬ (z 145 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c3039 : ¬ (z 190 = true) ∨ (z 242 = true) ∨ (z 193 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true) ∨ (z 246 = true) ∨ (z 196 = true))
    (c3042 : ¬ (z 283 = true) ∨ (z 190 = true) ∨ (z 291 = true) ∨ (z 292 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 145 = true) ∨ (z 146 = true) ∨ ¬ (z 195 = true) ∨ (z 246 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c738 : (z 270 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c3020 : (z 166 = true) ∨ (z 219 = true) ∨ (z 167 = true) ∨ (z 283 = true) ∨ (z 220 = true) ∨ (z 223 = true) ∨ (z 275 = true) ∨ (z 276 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    : (z 197 = true) ∨ (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 248 = true) ∨ (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit198 : (z 198 = true) := by
    simpa [neg6, neg2] using c2275
  have unit247 : (z 247 = true) := by
    simpa [neg5, neg7] using c2183
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg20, neg21] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, neg20] using c417
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, unit198] using c2176
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg7, neg0, neg6] using c2227
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, neg5, unit247] using c2137
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg0] using c2125
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, neg4, neg3] using c2045
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg14, unit244, neg3] using c1996
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit148 : (z 148 = true) := by
    simpa [unit293, unit294, unit244, unit245, unit147, unit196, neg0, neg1, neg2, neg8, neg9, neg10, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c3019
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit101 : (z 101 = true) := by
    simpa [unit146, unit148, neg1, neg6, neg23, neg24] using c3021
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg25, unit101, neg24] using c2472
  have unit57 : (z 57 = true) := by
    simpa [unit101, neg18, neg19, neg22] using c3000
  have unit149 : (z 149 = true) := by
    simpa [neg1, unit151] using c2367
  have unit59 : (z 59 = true) := by
    simpa [neg19, neg21, unit57] using c316
  have unit98 : (z 98 = true) := by
    simpa [neg1, unit149, unit148] using c2321
  have unit97 : (z 97 = true) := by
    simpa [unit147, unit148, unit149] using c2270
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, neg13, unit112, unit111] using c3001
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit148, unit98] using c2265
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, neg13, neg12] using c578
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, neg12] using c626
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, neg10, neg17] using c686
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit145, unit245, unit195, unit196] using c3038
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, unit245, unit244] using c1987
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, unit294, unit293] using c1895
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg14, unit241, unit293] using c1846
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit193, unit96, unit145, unit146, unit244, unit195, unit246, unit196] using c3039
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit190, unit291, unit292, unit242, unit243, unit193, unit96, unit145, unit146, unit195, unit246, unit196, neg14, neg15] using c3042
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg9, unit168, neg17] using c738
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, neg9, neg8] using c794
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg15, unit221, neg8] using c846
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit276 : (z 276 = true) := by
    simpa [unit166, unit219, unit167, unit283, unit220, unit223, unit275, neg11, neg13, neg14, neg15, neg16] using c3020
  simpa [unit275, unit274, unit276] using c992

theorem derive51_3045 (z : ℕ → Bool)
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    : (z 148 = true) ∨ ¬ (z 147 = true) ∨ (z 150 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit149 : (z 149 = true) := by
    simpa [neg0, neg2] using c2317
  simpa [neg0, neg1, unit149] using c2268

theorem derive51_3046 (z : ℕ → Bool)
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c3044 : (z 197 = true) ∨ (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 248 = true) ∨ (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true))
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c3045 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ (z 150 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2970 : ¬ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 153 = true))
    (c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c469 : (z 163 = true) ∨ (z 111 = true) ∨ (z 113 = true) ∨ ¬ (z 61 = true))
    (c2972 : ¬ (z 197 = true) ∨ ¬ (z 198 = true) ∨ (z 150 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 199 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 248 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 218 = true))
    : (z 200 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 248 = true) ∨ (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 163 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ (z 252 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit247 : (z 247 = true) := by
    simpa [neg3, neg5] using c2183
  have unit165 : (z 165 = true) := by
    simpa [neg10, neg11] using c525
  have unit58 : (z 58 = true) := by
    simpa [neg20, neg21, neg19] using c321
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg20, neg21] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, neg20] using c417
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg16, neg0, neg25] using c2377
  have unit198 : (z 198 = true) := by
    simpa [neg4, neg0] using c2275
  have unit197 : (z 197 = true) := by
    simpa [unit150, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, unit165, neg10, neg12, neg13, neg14, neg15, neg17, unit58, neg20, neg21, neg23, neg24, neg26, neg27] using c3044
  have unit147 : (z 147 = true) := by
    simpa [neg4, unit198, unit197] using c2229
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit150] using c3045
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit198, unit148] using c2223
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147, unit150, neg4, unit58, neg18, neg24, neg22, neg26] using c2970
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg3, unit146, unit198] using c2180
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit149] using c2367
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, neg3, unit247] using c2137
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg27, unit151, neg26] using c2472
  have unit100 : (z 100 = true) := by
    simpa [unit150, unit151, neg24] using c2420
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, neg23, neg17] using c2676
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, neg2, neg1] using c2045
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg12, unit244, neg1] using c1996
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, neg19, unit58] using c265
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, unit58, neg21] using c315
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c409
  have unit113 : (z 113 = true) := by
    simpa [neg11, unit111, unit61] using c469
  simpa [unit197, unit198, unit150, unit293, unit294, unit245, unit247, neg4, unit61, unit113, unit58, unit112, neg6, neg10, neg8, unit165, neg3, neg7, neg21, neg19, neg18, neg17, neg24, neg22, neg23, neg26, neg27, neg15] using c2972

theorem derive51_3047 (z : ℕ → Bool)
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c3046 : (z 200 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 248 = true) ∨ (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 163 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ (z 252 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true))
    (c2328 : (z 149 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    (c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    : (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 163 = true) ∨ (z 301 = true) ∨ (z 300 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit299 : (z 299 = true) := by
    simpa [neg8, neg7] using c2241
  have unit250 : (z 250 = true) := by
    simpa [neg13, neg14] using c2333
  have unit106 : (z 106 = true) := by
    simpa [neg15, neg16] using c168
  have unit58 : (z 58 = true) := by
    simpa [neg18, neg19, neg17] using c321
  have unit201 : (z 201 = true) := by
    simpa [neg23, neg25] using c2425
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg7, neg0, neg13] using c2285
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, unit250] using c2234
  have unit247 : (z 247 = true) := by
    simpa [unit248, neg0] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, neg8, unit299] using c2195
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg9, unit247, unit299] using c2146
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit200 : (z 200 = true) := by
    simpa [unit296, unit297, unit248, unit199, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg9, neg10, neg11, neg12, neg14, unit106, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25] using c3046
  have unit149 : (z 149 = true) := by
    simpa [unit199, unit200, unit201] using c2328
  have unit150 : (z 150 = true) := by
    simpa [neg23, unit201, unit200] using c2379
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit201, unit149] using c2374
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg23, unit150, neg22] using c2422
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg25, unit151, neg24] using c2472
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit100] using c2459
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit101, unit102, neg24] using c2515
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit52, unit102] using c6
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit52, unit102, neg15, neg17] using c2791
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit52] using c57
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit59, unit58, neg19] using c316
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, neg15] using c115
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit57, unit58] using c260
  simpa [unit56, unit55, unit57] using c209

theorem derive51_3048 (z : ℕ → Bool)
    (c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c130 : (z 207 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2552 : (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 307 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c3047 : (z 249 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ (z 163 = true) ∨ (z 301 = true) ∨ (z 300 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 218 = true) ∨ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg5, neg6, neg4] using c324
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg5, neg6] using c368
  have unit103 : (z 103 = true) := by
    simpa [neg11, neg9, neg7] using c2524
  have unit104 : (z 104 = true) := by
    simpa [unit103, neg10, neg11] using c20
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg12, neg9] using c2476
  have unit201 : (z 201 = true) := by
    simpa [unit202, neg12] using c2425
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg12, neg9, neg10] using c2531
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg1] using c2333
  have unit253 : (z 253 = true) := by
    simpa [neg1, neg0] using c2383
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit202, neg1, unit253] using c2436
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit254] using c2533
  have unit155 : (z 155 = true) := by
    simpa [neg10, unit205, neg9] using c28
  have unit207 : (z 207 = true) := by
    simpa [neg2, unit155, neg8] using c130
  have unit257 : (z 257 = true) := by
    simpa [unit155, unit205, unit207] using c86
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg8] using c126
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit205, unit206] using c35
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit309 : (z 309 = true) := by
    simpa [unit207, unit257, unit259] using c146
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit259, unit306] using c2561
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit308, unit309] using c2552
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit307, unit253, unit305] using c2446
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit307, unit208, unit258] using c196
  have unit158 : (z 158 = true) := by
    simpa [neg8, unit208, unit156] using c182
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, neg8] using c232
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit307, unit250, unit302] using c2296
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg0, unit303, unit302] using c2345
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit211, neg6, unit159] using c330
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit111, unit161, unit162] using c428
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit308, unit215, unit265] using c546
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit164, unit214, unit215] using c536
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit267, unit165, unit215] using c588
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit249 : (z 249 = true) := by
    simpa [unit271, unit270, unit217, unit216, unit164, unit163, unit301, unit300, unit307, unit308, unit309, unit218, neg0, neg1, neg2, neg3, neg4, neg5, neg6, unit104, unit103, neg7, unit202, neg11, neg12] using c3047
  have unit199 : (z 199 = true) := by
    simpa [neg0, unit250, unit249] using c2287
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg0, unit199, unit201] using c2330
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c2326
  have unit150 : (z 150 = true) := by
    simpa [unit202, unit201, unit200] using c2379
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit149, unit150, unit201] using c2373
  simpa [unit151, unit150, neg7] using c2418

theorem derive51_3050 (z : ℕ → Bool)
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c597 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 268 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    : ¬ (z 267 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg7, neg3, neg0] using c546
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg6, neg4] using c597
  have unit208 : (z 208 = true) := by
    simpa [unit265, neg5] using c2886
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c492
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg5] using c2745
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit262 : (z 262 = true) := by
    simpa [neg7, unit264, neg1] using c393
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg7, unit209, neg5] using c246
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg1, unit263] using c390
  simpa [unit262, unit261, unit211, unit265] using c2757

theorem derive51_3051 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c3050 : ¬ (z 267 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2968 : (z 103 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 210 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 218 = true) ∨ (z 308 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c3048 : (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 268 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ ¬ (z 309 = true) ∨ (z 255 = true) ∨ (z 308 = true) ∨ ¬ (z 151 = true) ∨ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 203 = true) ∨ (z 150 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2744
  have unit257 : (z 257 = true) := by
    simpa [unit258, neg4, neg1] using c147
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c2558
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit218 : (z 218 = true) := by
    simpa [neg1] using c2890
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg2, neg0, unit218] using c639
  have unit215 : (z 215 = true) := by
    simpa [neg2, unit217] using c583
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg3, neg2, unit215] using c537
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c484
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c433
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit212, unit213, unit215, neg0, neg1, neg4, neg6] using c3050
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, neg0] using c592
  have unit265 : (z 265 = true) := by
    simpa [neg6, unit267, unit215] using c543
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, unit266, unit265] using c495
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg1, unit258, unit265, unit266] using c2727
  have unit209 : (z 209 = true) := by
    simpa [neg1, unit258, unit265, unit266] using c2723
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, unit265] using c442
  have unit262 : (z 262 = true) := by
    simpa [neg6, unit264, unit212] using c393
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg6, unit209, neg1] using c246
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit208 : (z 208 = true) := by
    simpa [unit260, neg1, unit258] using c195
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg1, unit209] using c189
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, unit208] using c237
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg5, unit205] using c2534
  have unit154 : (z 154 = true) := by
    simpa [neg5, unit205, unit206] using c32
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit205, neg9] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit208, unit158] using c181
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg5] using c2483
  have unit153 : (z 153 = true) := by
    simpa [neg10, neg9, unit154] using c2528
  have unit103 : (z 103 = true) := by
    simpa [unit264, unit265, unit211, unit159, unit210, unit158, unit156, unit153, unit218, neg6] using c2968
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg8, unit253] using c2384
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg10, neg7, unit153] using c2472
  have unit152 : (z 152 = true) := by
    simpa [neg7, unit153] using c2468
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit100 : (z 100 = true) := by
    simpa [neg11, neg7, unit152] using c2420
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit101, unit100] using c2460
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, unit103, unit106] using c2676
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, unit103] using c11
  have unit108 : (z 108 = true) := by
    simpa [unit56, unit107, unit106] using c221
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit110 : (z 110 = true) := by
    simpa [unit251, neg8, unit105, unit107, unit108, unit109, unit152, unit157, neg9, unit154, unit153, neg10] using c3048
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit160, unit108, unit110] using c322
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit53] using c109
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit58] using c259
  simpa [unit56, unit55, unit57] using c210

theorem derive51_3052 (z : ℕ → Bool)
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c1048 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 275 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2397 : (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 304 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c1348 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c2097 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1648 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 287 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    : (z 267 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg1, neg2] using c484
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg1] using c433
  have unit218 : (z 218 = true) := by
    simpa [neg5] using c2890
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg6, unit218, neg4] using c696
  have unit258 : (z 258 = true) := by
    simpa [neg5] using c2744
  have unit309 : (z 309 = true) := by
    simpa [neg7, neg6] using c45
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg5] using c147
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg5] using c2558
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit266 : (z 266 = true) := by
    simpa [neg0, unit268] using c591
  have unit269 : (z 269 = true) := by
    simpa [unit268, neg0] using c641
  have unit265 : (z 265 = true) := by
    simpa [neg6, neg0, neg2] using c543
  have unit264 : (z 264 = true) := by
    simpa [neg1, unit265, unit266] using c494
  have unit271 : (z 271 = true) := by
    simpa [neg4, unit309, unit269] using c748
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg3, unit218, unit269] using c689
  have unit263 : (z 263 = true) := by
    simpa [unit213, unit264, unit265] using c444
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg6, unit212, unit264] using c396
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c342
  have unit272 : (z 272 = true) := by
    simpa [unit220, unit271, neg4] using c795
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg6, unit221, unit271] using c846
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c291
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit209 : (z 209 = true) := by
    simpa [unit261, unit260, neg5] using c245
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg7, unit258, unit260] using c196
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit276 : (z 276 = true) := by
    simpa [neg6, unit274, unit224] using c993
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c184
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit309, unit275] using c1048
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit207, unit206, unit257] using c88
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit278 : (z 278 = true) := by
    simpa [unit226, unit277, unit276] using c1095
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg6, unit227, unit277] using c1146
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit255, unit254, unit305] using c2490
  have unit304 : (z 304 = true) := by
    simpa [neg6, unit306, unit254] using c2493
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit303 : (z 303 = true) := by
    simpa [unit253, unit304, unit305] using c2444
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit309, unit304] using c2397
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg6, unit251, unit303] using c2346
  have unit282 : (z 282 = true) := by
    simpa [neg6, unit280, unit230] using c1293
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit229, unit230, unit281] using c1289
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit252, unit251, unit302] using c2340
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit283 : (z 283 = true) := by
    simpa [unit282, unit309, unit281] using c1348
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit284 : (z 284 = true) := by
    simpa [unit232, unit283, unit282] using c1395
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit231] using c1383
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg6, unit233, unit283] using c1446
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit232, unit233, unit284] using c1439
  have unit298 : (z 298 = true) := by
    simpa [neg6, unit300, unit248] using c2193
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit249, unit248, unit299] using c2190
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit285, unit284] using c1492
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit285] using c1541
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  have unit297 : (z 297 = true) := by
    simpa [unit247, unit298, unit299] using c2144
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c1533
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit309, unit298] using c2097
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit288 : (z 288 = true) := by
    simpa [neg6, unit286, unit236] using c1593
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit235, unit236, unit287] using c1589
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg6, unit245, unit297] using c2046
  have unit289 : (z 289 = true) := by
    simpa [unit288, unit309, unit287] using c1648
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c1634
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c1683
  have unit290 : (z 290 = true) := by
    simpa [unit238, unit289, unit288] using c1695
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg6, unit239, unit289] using c1746
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c1792
  simpa [neg6, unit292, unit294, unit242] using c1893

theorem derive51_3053 (z : ℕ → Bool)
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c3052 : (z 267 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : (z 214 = true) ∨ (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit215 : (z 215 = true) := by
    simpa [neg4, neg1] using c583
  have unit218 : (z 218 = true) := by
    simpa [neg3] using c2890
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg5, unit218, neg2] using c696
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, unit215] using c484
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg0] using c433
  have unit267 : (z 267 = true) := by
    simpa [neg0, unit215, neg1, neg2, neg3, neg5, neg6] using c3052
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg5, unit215, unit267] using c546
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg4, unit268, unit267] using c595
  have unit208 : (z 208 = true) := by
    simpa [unit265, neg3] using c2886
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c491
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg3] using c2745
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg6, unit208, unit258] using c196
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg5, unit212, unit264] using c396
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg5, unit209, neg3] using c246
  simpa [unit261, unit260, unit262] using c291

theorem derive51_3054 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c3053 : (z 214 = true) ∨ (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit218 : (z 218 = true) := by
    simpa [neg2] using c2890
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, unit218, neg1] using c696
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit309 : (z 309 = true) := by
    simpa [neg5, neg4] using c45
  have unit215 : (z 215 = true) := by
    simpa [neg3, neg0] using c583
  have unit214 : (z 214 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3053
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, unit215, unit214] using c540
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit268] using c2867
  have unit264 : (z 264 = true) := by
    simpa [neg5, unit266, unit214] using c493
  have unit208 : (z 208 = true) := by
    simpa [unit265, neg2] using c2886
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit265, unit264, unit309] using c448
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg2] using c2745
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg5, unit208, unit258] using c196
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c392
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg4, unit209, neg2] using c246
  simpa [unit261, unit260, unit262] using c291

theorem derive51_3055 (z : ℕ → Bool)
    (c3054 : (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c2747 : (z 210 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2752 : ¬ (z 265 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true) ∨ (z 215 = true) ∨ (z 216 = true) ∨ ¬ (z 259 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2386 : (z 201 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2139 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 248 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2097 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 298 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1348 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 281 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true))
    : ¬ (z 208 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit217 : (z 217 = true) := by
    simpa [neg3, neg4, neg5, neg6, neg7] using c3054
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg5, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg5] using c533
  have unit218 : (z 218 = true) := by
    simpa [neg4] using c2890
  have unit166 : (z 166 = true) := by
    simpa [neg5, unit217, unit218] using c636
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg6, unit218, neg3] using c696
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit309 : (z 309 = true) := by
    simpa [neg7, neg6] using c45
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg4] using c147
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg4] using c2558
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg7, neg0, unit258] using c196
  have unit207 : (z 207 = true) := by
    simpa [neg0, neg4, neg1] using c189
  have unit210 : (z 210 = true) := by
    simpa [unit214, unit215, neg0, neg4] using c2747
  have unit262 : (z 262 = true) := by
    simpa [neg2, unit260] using c291
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, neg0, unit210] using c238
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit268, unit210, unit215, neg5, neg4] using c2752
  have unit211 : (z 211 = true) := by
    simpa [unit262, neg2, unit265] using c2757
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit262, unit210] using c340
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg2, neg1, unit211] using c288
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit214] using c434
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg6, unit212, unit262] using c396
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c225
  have unit163 : (z 163 = true) := by
    simpa [unit215, unit214, unit213] using c487
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c438
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, neg0] using c182
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c126
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c73
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit155, unit154, unit205] using c28
  have unit271 : (z 271 = true) := by
    simpa [neg3, unit309, unit269] using c748
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit219, neg3, unit218] using c740
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit205] using c2534
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg7, unit220, neg3] using c796
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit255] using c2483
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit202, unit253] using c2432
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg6, unit221, unit271] using c846
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg7, unit253, unit305] using c2446
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit252 : (z 252 = true) := by
    simpa [unit304, unit254, unit202] using c2435
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit251 : (z 251 = true) := by
    simpa [unit201, unit252, unit253] using c2386
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit223 : (z 223 = true) := by
    simpa [unit171, unit222, unit221] using c887
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit302, unit252] using c2339
  have unit301 : (z 301 = true) := by
    simpa [neg6, unit303, unit251] using c2343
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit199, unit250] using c2282
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit171, unit172, unit223] using c931
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit275 : (z 275 = true) := by
    simpa [neg7, unit273, unit223] using c943
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg7, unit250, unit302] using c2296
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit301, unit251] using c2289
  have unit248 : (z 248 = true) := by
    simpa [unit198, unit249, unit250] using c2236
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit225 : (z 225 = true) := by
    simpa [unit173, unit224, unit223] using c987
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg6, unit224, unit274] using c996
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c2191
  have unit247 : (z 247 = true) := by
    simpa [unit197, unit248, unit249] using c2186
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit226 : (z 226 = true) := by
    simpa [unit174, unit225, unit224] using c1037
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit174, unit175, unit226] using c1081
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit297 : (z 297 = true) := by
    simpa [neg7, unit299, unit247] using c2143
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit298, unit248] using c2139
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit278 : (z 278 = true) := by
    simpa [neg7, unit276, unit226] using c1093
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit277, unit175, unit225] using c1088
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit309, unit298] using c2097
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg6, unit245, unit297] using c2046
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit244] using c1982
  have unit281 : (z 281 = true) := by
    simpa [neg7, unit279, unit229] using c1243
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit229] using c1231
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c1276
  have unit231 : (z 231 = true) := by
    simpa [unit179, unit230, unit229] using c1287
  have unit282 : (z 282 = true) := by
    simpa [neg6, unit280, unit230] using c1293
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, unit294, unit293] using c1895
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg7, unit241, unit293] using c1846
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit232 : (z 232 = true) := by
    simpa [unit180, unit231, unit230] using c1337
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit283 : (z 283 = true) := by
    simpa [unit282, unit309, unit281] using c1348
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit240 : (z 240 = true) := by
    simpa [unit292, unit242, unit190] using c1835
  have unit239 : (z 239 = true) := by
    simpa [unit189, unit240, unit241] using c1786
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit283, unit231] using c1390
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit232] using c1381
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit290, unit240] using c1739
  have unit289 : (z 289 = true) := by
    simpa [neg6, unit291, unit239] using c1743
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg6, unit233, unit283] using c1446
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c1426
  have unit234 : (z 234 = true) := by
    simpa [unit182, unit233, unit232] using c1437
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg7, unit238, unit290] using c1696
  have unit235 : (z 235 = true) := by
    simpa [unit183, unit234, unit233] using c1487
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  simpa [neg7, unit285, unit287, unit235] using c1543

theorem derive51_3056 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c2881 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    : (z 208 = true) ∨ (z 261 = true) ∨ ¬ (z 214 = true) ∨ (z 268 = true) ∨ ¬ (z 259 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg0, neg4, unit258] using c195
  have unit265 : (z 265 = true) := by
    simpa [neg0, neg4] using c2886
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg1, unit260] using c292
  have unit266 : (z 266 = true) := by
    simpa [unit265, neg3] using c2867
  have unit263 : (z 263 = true) := by
    simpa [unit262, neg1] using c341
  have unit264 : (z 264 = true) := by
    simpa [unit262, unit263, neg0, neg4] using c2881
  simpa [neg5, neg2, unit264, unit266] using c496

theorem derive51_3057 (z : ℕ → Bool)
    (c3054 : (z 217 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c3056 : (z 208 = true) ∨ (z 261 = true) ∨ ¬ (z 214 = true) ∨ (z 268 = true) ∨ ¬ (z 259 = true) ∨ (z 307 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c3055 : ¬ (z 208 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    : (z 261 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit217 : (z 217 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5] using c3054
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg3, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg3] using c533
  have unit218 : (z 218 = true) := by
    simpa [neg2] using c2890
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, unit218, neg1] using c696
  have unit208 : (z 208 = true) := by
    simpa [neg0, unit214, unit268, neg2, neg5] using c3056
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg2] using c2745
  simpa [unit208, unit209, neg0, neg1, neg2, neg3, neg4, neg5] using c3055

theorem derive51_3058 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2744
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg1] using c147
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c2558
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit260 : (z 260 = true) := by
    simpa [neg1, neg0] using c242
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, neg1, neg0] using c246
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg3, unit258, unit260] using c196
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit258, unit206] using c140
  simpa [unit208, unit207, unit209] using c183

theorem derive51_3059 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg2] using c2745
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit258, neg1] using c140
  simpa [unit208, unit207, neg0] using c183

theorem derive51_3060 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c2881 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit258 : (z 258 = true) := by
    simpa [neg5] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg0, neg5, unit258] using c195
  have unit265 : (z 265 = true) := by
    simpa [neg0, neg5] using c2886
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, neg1, neg5, unit258] using c2724
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg4, unit260] using c292
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg6, neg2, unit265] using c546
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, neg1] using c284
  have unit263 : (z 263 = true) := by
    simpa [unit262, neg4] using c341
  have unit264 : (z 264 = true) := by
    simpa [unit262, unit263, neg0, neg5] using c2881
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, neg3] using c592
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit214 : (z 214 = true) := by
    simpa [unit266, unit265, unit264] using c495
  simpa [unit213, unit212, unit214] using c434

theorem derive51_3061 (z : ℕ → Bool)
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c3057 : (z 261 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c3060 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c597 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 268 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c2721 : ¬ (z 264 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    : ¬ (z 214 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, neg3, neg4] using c3058
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2744
  have unit218 : (z 218 = true) := by
    simpa [neg1] using c2890
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit261, neg1, neg2, neg3, neg4] using c3057
  have unit268 : (z 268 = true) := by
    simpa [neg3, unit270, unit218] using c693
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg2, unit268, unit218] using c639
  have unit215 : (z 215 = true) := by
    simpa [neg2, unit217] using c583
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg1] using c147
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c2558
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit209 : (z 209 = true) := by
    simpa [unit206, neg1] using c3059
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit215, unit268, unit261, neg1, neg3] using c3060
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg4, unit208, unit258] using c196
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg2, unit215, neg0] using c540
  have unit264 : (z 264 = true) := by
    simpa [neg4, unit266, neg0] using c493
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit309, unit268] using c597
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg3, unit262, unit264] using c396
  have unit265 : (z 265 = true) := by
    simpa [neg3, unit267, unit215] using c543
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit264, unit212, unit265, unit266] using c2721
  simpa [unit213, neg0, unit265, unit215] using c489

theorem derive51_3062 (z : ℕ → Bool)
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    : ¬ (z 202 = true) ∨ (z 254 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 157 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) ∨ (z 164 = true) ∨ (z 214 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit159 : (z 159 = true) := by
    simpa [neg6, neg7] using c2737
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg1, neg0, neg3] using c2480
  have unit203 : (z 203 = true) := by
    simpa [neg0, neg3] using c2476
  have unit153 : ¬ (z 153 = true) := by
    simpa [neg2, unit203, neg4] using c2530
  have unit103 : (z 103 = true) := by
    simpa [unit153, unit152] using c2517
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit153, unit103, neg4] using c19
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit104, unit103] using c66
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c117
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, neg5] using c173
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c218
  have unit160 : (z 160 = true) := by
    simpa [unit108, unit159, neg7] using c279
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c267
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit160] using c323
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg6, unit160] using c376
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  simpa [neg9, unit162, neg8, unit112] using c477

theorem derive51_3063 (z : ℕ → Bool)
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c371 : (z 59 = true) ∨ (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c310 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2969 : (z 112 = true) ∨ (z 111 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 248 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ (z 160 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ (z 202 = true) ∨ (z 251 = true) ∨ ¬ (z 218 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    : (z 111 = true) ∨ (z 160 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 250 = true) ∨ (z 251 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ (z 202 = true) ∨ (z 161 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit162 : (z 162 = true) := by
    simpa [neg15, neg1] using c375
  have unit58 : ¬ (z 58 = true) := by
    simpa [neg1, neg4, neg2] using c322
  have unit201 : (z 201 = true) := by
    simpa [neg14, neg13] using c2425
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg0, neg15, unit162] using c428
  have unit59 : (z 59 = true) := by
    simpa [neg0, neg2, neg3] using c371
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg0, neg2] using c418
  have unit165 : (z 165 = true) := by
    simpa [neg17, unit163] using c525
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit58, unit59] using c310
  have unit56 : (z 56 = true) := by
    simpa [unit57, unit58] using c259
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit57, unit56, neg5] using c216
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit55, unit56] using c160
  have unit53 : (z 53 = true) := by
    simpa [unit54, unit55] using c109
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit54, unit53, neg9] using c64
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit52, unit53] using c6
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit52] using c2509
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg13, unit101, neg12] using c2472
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, neg8] using c2418
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit150, neg14, unit201] using c2379
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg11, unit149, unit201] using c2330
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit199, neg11, neg10] using c2287
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg7, unit198, neg10] using c2238
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, neg7, neg6] using c2195
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg22, unit247, neg6] using c2146
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  simpa [unit112, neg0, neg16, neg17, neg18, unit165, unit248, unit296, unit297, neg19, neg3, neg1, neg4, neg5, neg8, neg9, neg12, neg13, neg14, neg11, neg20, neg22, neg21, neg10] using c2969

theorem derive51_3064 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3057 : (z 261 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c3060 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c3061 : ¬ (z 214 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c3050 : ¬ (z 267 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3062 : ¬ (z 202 = true) ∨ (z 254 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 157 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) ∨ (z 164 = true) ∨ (z 214 = true))
    (c2967 : ¬ (z 203 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 218 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2968 : (z 103 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 210 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 218 = true) ∨ (z 308 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c3048 : (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c3063 : (z 111 = true) ∨ (z 160 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 250 = true) ∨ (z 251 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ (z 202 = true) ∨ (z 161 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true))
    (c719 : (z 168 = true) ∨ (z 116 = true) ∨ (z 118 = true) ∨ ¬ (z 66 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c771 : (z 67 = true) ∨ (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 117 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c821 : (z 68 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true))
    (c3051 : ¬ (z 268 = true) ∨ ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 164 = true) ∨ ¬ (z 309 = true) ∨ (z 255 = true) ∨ (z 308 = true) ∨ ¬ (z 151 = true) ∨ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 203 = true) ∨ (z 150 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2323 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 150 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c971 : (z 71 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c959 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c1015 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 73 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1022 : (z 174 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1060 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c2270 : (z 97 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1078 : (z 124 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c1109 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2222 : (z 198 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1165 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 76 = true))
    (c1210 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2179 : (z 146 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1169 : (z 177 = true) ∨ (z 125 = true) ∨ (z 127 = true) ∨ ¬ (z 75 = true))
    (c1259 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2069 : (z 195 = true) ∨ (z 143 = true) ∨ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1227 : (z 229 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 127 = true))
    (c1224 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 126 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true))
    (c3016 : (z 281 = true) ∨ ¬ (z 277 = true) ∨ (z 283 = true) ∨ ¬ (z 309 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1274 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 127 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1322 : (z 180 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1394 : (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1428 : (z 131 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1544 : (z 235 = true) ∨ (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit218 : (z 218 = true) := by
    simpa [neg0] using c2890
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg0] using c147
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg2, neg3] using c3058
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit261, neg0, neg1, neg2, neg3] using c3057
  have unit268 : (z 268 = true) := by
    simpa [neg2, unit270, unit218] using c693
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg1, unit268, unit218] using c639
  have unit215 : (z 215 = true) := by
    simpa [neg1, unit217] using c583
  have unit209 : (z 209 = true) := by
    simpa [unit206, neg0] using c3059
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit215, unit268, unit261, neg0, neg2] using c3060
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg3, unit208, unit258] using c196
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0, unit209] using c189
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3061
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c484
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c433
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit212, unit213, unit215, unit268, neg0, unit309, neg2] using c3050
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2, unit212, unit262] using c396
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c592
  have unit265 : (z 265 = true) := by
    simpa [neg2, unit267, unit215] using c543
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, unit265] using c442
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, neg1] using c535
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, unit258, unit265, unit266] using c2727
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg3, unit261, unit263] using c343
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, unit208] using c237
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit208, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, unit204, unit205] using c2538
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit255] using c2483
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg3, unit253, unit305] using c2446
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit254, unit255, unit204, unit154, unit157, unit161, unit158, unit164, unit214] using c3062
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit261, unit260, unit209, unit208, unit207, unit205, unit255, unit202, unit206, unit218] using c2967
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit202, unit254, unit253] using c2437
  have unit153 : (z 153 = true) := by
    simpa [unit203, unit204, unit154] using c2528
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c2425
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit253] using c2384
  have unit103 : (z 103 = true) := by
    simpa [unit264, unit265, unit211, unit159, unit210, unit158, unit156, unit153, unit218, neg2] using c2968
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit303, unit302] using c2345
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit204, unit103] using c2523
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg3, unit250, unit302] using c2296
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit110 : (z 110 = true) := by
    simpa [unit251, unit252, unit105, unit107, unit108, unit109, unit152, unit157, unit204, unit154, unit153, unit203] using c3048
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit160, unit108, unit110] using c322
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit111 : (z 111 = true) := by
    simpa [unit160, unit110, unit109, unit108, unit107, unit299, unit300, unit152, unit104, unit250, unit251, unit153, unit203, unit202, unit161, unit271, unit164, unit217, unit270, unit218, neg2, neg3] using c3063
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit162, unit110] using c424
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit161, unit111] using c427
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit161, unit109, unit111] using c372
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit163, unit111] using c474
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit57 : (z 57 = true) := by
    simpa [unit58, unit59] using c309
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c359
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit58, unit57, unit108] using c266
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit56, unit57] using c210
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, unit111] using c415
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c460
  have unit54 : (z 54 = true) := by
    simpa [unit55, unit56] using c159
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c509
  have unit114 : (z 114 = true) := by
    simpa [unit62, unit113, unit112] using c521
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit55, unit54, unit105] using c116
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit165, unit63, unit113] using c572
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit114] using c565
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c610
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit53, unit54] using c58
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit115, unit165, unit166] using c628
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c659
  have unit102 : (z 102 = true) := by
    simpa [unit52, unit53] using c5
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit117] using c715
  have unit118 : (z 118 = true) := by
    simpa [unit168, unit116, unit66] using c719
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c760
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit52, unit102, unit153] using c2516
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit119 : (z 119 = true) := by
    simpa [unit67, unit118, unit117] using c771
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit120 : (z 120 = true) := by
    simpa [unit68, unit119, unit118] using c821
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c809
  have unit151 : (z 151 = true) := by
    simpa [unit101, unit152, unit153] using c2470
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2460
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg2, unit221, unit271] using c846
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit120] using c865
  have unit150 : (z 150 = true) := by
    simpa [unit268, neg0, neg1, unit164, unit309, unit255, neg2, unit151, unit252, unit204, unit203] using c3051
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2409
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c910
  have unit200 : (z 200 = true) := by
    simpa [unit252, unit202, unit150] using c2377
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit201, unit151] using c2373
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit200, unit150] using c2323
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit123 : (z 123 = true) := by
    simpa [unit71, unit122, unit121] using c971
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c959
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit123] using c1015
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit251, unit149, unit201] using c2330
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, unit224, unit225] using c1036
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit174, unit72, unit122] using c1022
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c1060
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit199, unit251, unit250] using c2287
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c2259
  have unit147 : (z 147 = true) := by
    simpa [unit97, unit148, unit149] using c2270
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c1117
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit124, unit174, unit175] using c1078
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c1109
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit198, unit96, unit148] using c2222
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit147] using c2216
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit126] using c1165
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c1210
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg3, unit247, unit299] using c2146
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit146, unit198, unit197] using c2179
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit177, unit227, unit228] using c1186
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit127 : (z 127 = true) := by
    simpa [unit177, unit125, unit75] using c1169
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c1259
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, unit248, unit247] using c2137
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit143 : (z 143 = true) := by
    simpa [unit195, unit145, unit93] using c2069
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit229, unit279, unit280] using c1244
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit179 : (z 179 = true) := by
    simpa [unit229, unit177, unit127] using c1227
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit178, unit126] using c1224
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, unit143] using c2027
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit141 : (z 141 = true) := by
    simpa [unit91, unit142, unit143] using c1970
  have unit283 : (z 283 = true) := by
    simpa [unit281, unit277, unit309] using c3016
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit230, unit128, unit178] using c1280
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit179, unit127] using c1274
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, unit297, unit296] using c2045
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg3, unit244, unit296] using c1996
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit180, unit230, unit231] using c1336
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit180, unit78, unit128] using c1322
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c1326
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit232, unit282, unit283] using c1394
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c1384
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c1433
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c1368
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c1375
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, unit294, unit293] using c1895
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit140, unit192] using c1880
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit284, unit283] using c1442
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit131, unit181, unit182] using c1428
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit286 : (z 286 = true) := by
    simpa [unit285, unit284] using c1491
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit183, unit233, unit234] using c1486
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, unit241, unit240] using c1787
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit235, unit285, unit286] using c1544
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit287, unit286] using c1592
  simpa [unit288, unit287, unit289] using c1641

theorem derive51_3065 (z : ℕ → Bool)
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    : ¬ (z 209 = true) ∨ (z 164 = true) ∨ (z 266 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit256 : (z 256 = true) := by
    simpa [neg5] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg5, neg6] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [neg5, unit258] using c191
  have unit261 : (z 261 = true) := by
    simpa [neg7, neg5, neg0] using c243
  have unit262 : (z 262 = true) := by
    simpa [unit261, neg6, unit260] using c298
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg7, neg3, unit262] using c396
  have unit265 : (z 265 = true) := by
    simpa [unit264, neg2] using c491
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, unit265] using c442
  have unit211 : (z 211 = true) := by
    simpa [unit263, unit262, unit261] using c345
  have unit210 : (z 210 = true) := by
    simpa [neg0, unit211] using c284
  have unit161 : (z 161 = true) := by
    simpa [neg4, neg3, unit211] using c387
  have unit208 : (z 208 = true) := by
    simpa [neg0, unit260, unit210] using c239
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg5, unit207, neg0] using c188
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, neg0] using c231
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, neg3] using c381
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  simpa [unit163, unit162, neg1] using c475

theorem derive51_3066 (z : ℕ → Bool)
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c3065 : ¬ (z 209 = true) ∨ (z 164 = true) ∨ (z 266 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    : (z 266 = true) ∨ (z 214 = true) ∨ (z 259 = true) ∨ (z 216 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit215 : (z 215 = true) := by
    simpa [neg1, neg3] using c533
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg1, unit215] using c484
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg1] using c433
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg2, neg4] using c2697
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg0, neg1, neg3] using c535
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit164, neg0, unit212, unit213, neg2, neg4, neg5] using c3065
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit264 : (z 264 = true) := by
    simpa [neg5, unit262, unit212] using c393
  have unit265 : (z 265 = true) := by
    simpa [unit264, neg4, unit263] using c448
  simpa [neg1, neg0, unit265, unit264] using c495

theorem derive51_3067 (z : ℕ → Bool)
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    : (z 209 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg4, neg3] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, neg3] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg1, unit263] using c390
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, neg1] using c334
  simpa [unit210, neg0, unit211] using c283

theorem derive51_3068 (z : ℕ → Bool)
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c3066 : (z 266 = true) ∨ (z 214 = true) ∨ (z 259 = true) ∨ (z 216 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c3067 : (z 209 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c895 : (z 222 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c40 : (z 205 = true) ∨ (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2547 : (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 256 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1198 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 278 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c2247 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 301 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c1498 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2, neg3] using c3064
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit215 : (z 215 = true) := by
    simpa [neg0, neg1] using c533
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg1, unit215] using c584
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, unit215] using c484
  have unit218 : (z 218 = true) := by
    simpa [unit217, neg1] using c633
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg0] using c433
  have unit266 : (z 266 = true) := by
    simpa [neg0, unit259, neg1, unit309, neg2] using c3066
  have unit209 : (z 209 = true) := by
    simpa [unit212, unit213, unit260, unit259] using c3067
  have unit261 : (z 261 = true) := by
    simpa [neg2, unit259, unit209] using c243
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit309, unit260] using c298
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2, unit212, unit262] using c396
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg0, unit264, unit266] using c494
  have unit267 : (z 267 = true) := by
    simpa [neg2, unit265, unit215] using c543
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit268 : (z 268 = true) := by
    simpa [neg1, unit267, unit266] using c595
  have unit269 : (z 269 = true) := by
    simpa [unit217, unit268, unit267] using c645
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg3, unit261, unit263] using c346
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg2, unit218, unit268] using c696
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit269] using c689
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c334
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit210, unit209, unit260] using c240
  have unit273 : (z 273 = true) := by
    simpa [neg2, unit271, unit221] using c843
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c184
  have unit274 : (z 274 = true) := by
    simpa [unit222, unit273, unit272] using c895
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit207, unit206, unit257] using c88
  have unit275 : (z 275 = true) := by
    simpa [unit223, unit274, unit273] using c945
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg2, unit224, unit274] using c996
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit205, unit256, unit257] using c40
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit309, unit256] using c2547
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg2, unit254, unit306] using c2496
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit255, unit254, unit305] using c2490
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c2442
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit279 : (z 279 = true) := by
    simpa [neg2, unit277, unit227] using c1143
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit309, unit278] using c1198
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit301 : (z 301 = true) := by
    simpa [neg2, unit303, unit251] using c2343
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit252, unit251, unit302] using c2340
  have unit281 : (z 281 = true) := by
    simpa [unit229, unit280, unit279] using c1245
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit300 : (z 300 = true) := by
    simpa [unit250, unit301, unit302] using c2294
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg2, unit230, unit280] using c1296
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit229, unit230, unit281] using c1289
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit309, unit301] using c2247
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit277, unit229] using c2615
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit282] using c1391
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit249, unit248, unit299] using c2190
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg2, unit248, unit300] using c2196
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit231] using c1383
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit285 : (z 285 = true) := by
    simpa [neg2, unit283, unit233] using c1443
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit232, unit233, unit284] using c1439
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit286 : (z 286 = true) := by
    simpa [unit285, unit309, unit284] using c1498
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit295 : (z 295 = true) := by
    simpa [neg2, unit297, unit245] using c2043
  have unit287 : (z 287 = true) := by
    simpa [unit235, unit286, unit285] using c1545
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c1533
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit294 : (z 294 = true) := by
    simpa [unit244, unit295, unit296] using c1994
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg2, unit236, unit286] using c1596
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit235, unit236, unit287] using c1589
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit293 : (z 293 = true) := by
    simpa [unit243, unit294, unit295] using c1944
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg2, unit242, unit294] using c1896
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit288, unit287] using c1642
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c1634
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg2, unit289, unit291] using c1743
  simpa [unit238, unit237, unit239] using c1683

theorem derive51_3069 (z : ℕ → Bool)
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    : ¬ (z 209 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg3, neg4] using c2697
  have unit260 : (z 260 = true) := by
    simpa [neg3, unit258] using c191
  have unit261 : (z 261 = true) := by
    simpa [neg5, neg3, neg0] using c243
  have unit210 : (z 210 = true) := by
    simpa [neg0, neg1] using c284
  have unit262 : (z 262 = true) := by
    simpa [unit261, neg4, unit260] using c298
  simpa [neg2, neg1, unit262, unit210] using c340

theorem derive51_3070 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3069 : ¬ (z 209 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2666 : ¬ (z 210 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 201 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit309 : (z 309 = true) := by
    simpa [neg5, neg4] using c45
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg1, neg2, neg3, unit309, neg4] using c3069
  have unit256 : (z 256 = true) := by
    simpa [neg3] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg3, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, neg0] using c234
  have unit160 : (z 160 = true) := by
    simpa [neg2, neg1, neg0] using c337
  have unit159 : (z 159 = true) := by
    simpa [unit209, neg0, neg1] using c286
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit158 : (z 158 = true) := by
    simpa [unit159, neg0, unit160] using c281
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c176
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, neg5, neg4] using c2698
  simpa [neg0, unit160, unit159, unit201, unit204, unit209, unit207, unit255, unit206] using c2666

theorem derive51_3071 (z : ℕ → Bool)
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3069 : ¬ (z 209 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3070 : ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2667 : ¬ (z 208 = true) ∨ ¬ (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit214 : (z 214 = true) := by
    simpa [neg1, neg2, neg3] using c3068
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2, neg3] using c3064
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg0, unit214] using c434
  have unit211 : (z 211 = true) := by
    simpa [unit212, neg0] using c383
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit212, unit259, unit309, neg2] using c3069
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, unit259, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212, unit259, neg2, neg3] using c3070
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit262, unit210, unit212] using c335
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit208, unit209, unit207, unit206, unit258] using c2667
  have unit157 : (z 157 = true) := by
    simpa [unit209, unit208, unit207] using c187
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c275
  simpa [unit156, unit157, unit208, unit158] using c181

theorem derive51_3072 (z : ℕ → Bool)
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3071 : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2659 : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c898 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 272 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1029 : (z 123 = true) ∨ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2982 : ¬ (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ ¬ (z 175 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c1079 : (z 124 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1947 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 295 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    (c2607 : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c3016 : (z 281 = true) ∨ ¬ (z 277 = true) ∨ (z 283 = true) ∨ ¬ (z 309 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1394 : (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    : ¬ (z 158 = true) ∨ ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ (z 201 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ (z 208 = true) ∨ (z 215 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit157 : (z 157 = true) := by
    simpa [neg17, neg12] using c2896
  have unit214 : (z 214 = true) := by
    simpa [neg19, neg20, neg21] using c3068
  have unit213 : (z 213 = true) := by
    simpa [neg19, neg20, neg21] using c3071
  have unit163 : (z 163 = true) := by
    simpa [neg16, unit214, unit213] using c487
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit214, neg18] using c482
  have unit161 : (z 161 = true) := by
    simpa [neg18, unit213, unit163] using c431
  have unit217 : (z 217 = true) := by
    simpa [neg19, neg16] using c583
  have unit309 : (z 309 = true) := by
    simpa [neg21, neg20] using c45
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg17, neg0] using c276
  have unit106 : ¬ (z 106 = true) := by
    simpa [neg15, neg12, neg0] using c180
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg0, neg12, neg15, neg17] using c2659
  have unit107 : (z 107 = true) := by
    simpa [neg17, neg0, unit157] using c229
  have unit110 : (z 110 = true) := by
    simpa [unit160, unit161, neg18] using c378
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, neg11] using c72
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg16, unit113, unit163] using c530
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit112, unit113, unit164] using c523
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, neg9] using c2474
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg7, unit152, neg10] using c2480
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit166, neg19, unit217] using c636
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit200 : (z 200 = true) := by
    simpa [neg8, unit202] using c2375
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, unit217] using c684
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, neg14, neg13] using c694
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit167] using c673
  have unit168 : (z 168 = true) := by
    simpa [unit218, unit166, unit116] using c677
  have unit199 : (z 199 = true) := by
    simpa [neg6, neg8, unit149] using c2327
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit169 : (z 169 = true) := by
    simpa [unit117, unit168, unit167] using c729
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit197 : (z 197 = true) := by
    simpa [neg4, neg5, unit199] using c2231
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit170] using c823
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg3, neg4] using c2181
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg2, unit197, neg5] using c2188
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit273 : (z 273 = true) := by
    simpa [neg20, unit271, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg3] using c2134
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, neg2, neg1] using c2145
  have unit195 : (z 195 = true) := by
    simpa [unit145, unit196, unit197] using c2128
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit309, unit272] using c898
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, neg1] using c2092
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit144, unit143, unit194] using c2024
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg21, unit223, unit273] using c946
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit173] using c973
  have unit295 : (z 295 = true) := by
    simpa [neg20, unit297, unit245] using c2043
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit175 : (z 175 = true) := by
    simpa [unit123, unit174, unit173] using c1029
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c1018
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : (z 294 = true) := by
    simpa [neg21, unit296, unit244] using c1993
  have unit191 : (z 191 = true) := by
    simpa [unit141, unit192, unit193] using c1928
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg20, unit227, unit277] using c1146
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit279, unit227, unit226, unit175] using c2982
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c1067
  have unit176 : (z 176 = true) := by
    simpa [unit124, unit175, unit174] using c1079
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg20, unit242, unit294] using c1896
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit309, unit295] using c1947
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit191] using c1874
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit229, unit279, unit280] using c1244
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit226, unit176] using c1135
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit227, unit175] using c1132
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit228, unit176] using c1182
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit124, unit176, unit177] using c2607
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit176] using c1123
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit189 : (z 189 = true) := by
    simpa [unit139, unit190, unit191] using c1828
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1818
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit283 : (z 283 = true) := by
    simpa [unit281, unit277, unit309] using c3016
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit230, unit128, unit178] using c1280
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit180, unit230, unit231] using c1336
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg21, unit238, unit290] using c1696
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit232, unit282, unit283] using c1394
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit284, unit283] using c1442
  simpa [unit285, unit284, unit286] using c1491

theorem derive51_3073 (z : ℕ → Bool)
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c3071 : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2670 : ¬ (z 210 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c3072 : ¬ (z 158 = true) ∨ ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ (z 201 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ (z 208 = true) ∨ (z 215 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2689 : (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2588 : ¬ (z 291 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 212 = true) ∨ (z 209 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg2, neg3, neg4] using c3064
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, unit259, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit213 : (z 213 = true) := by
    simpa [neg2, neg3, neg4] using c3071
  have unit214 : (z 214 = true) := by
    simpa [neg2, neg3, neg4] using c3068
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, unit213, unit214] using c439
  have unit162 : (z 162 = true) := by
    simpa [neg0, unit213, unit214] using c436
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, unit213] using c384
  have unit266 : (z 266 = true) := by
    simpa [neg4, unit264, unit214] using c493
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg0] using c333
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, neg1, unit211] using c285
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg2, unit266, unit214] using c540
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1, unit210] using c234
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg1] using c183
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, unit205, unit257] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, unit259, unit306, neg4, neg3, unit309] using c2564
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit303, unit305] using c2443
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, neg4, neg3] using c2698
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, unit204, unit205] using c2538
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit198 : (z 198 = true) := by
    simpa [unit210, unit159, unit162, unit201, unit251, unit204, unit254, neg1, unit250, unit207, unit255, unit206] using c2670
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit250, unit302, unit301] using c2295
  have unit248 : (z 248 = true) := by
    simpa [unit300, unit250, unit198] using c2235
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit298 : (z 298 = true) := by
    simpa [neg3, unit300, unit248] using c2193
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit298, unit299, unit248, unit198, unit249, unit251, unit254, unit201, unit203, unit204, unit155, unit156, unit269, unit268, unit208, unit215, unit159, unit162, neg2, neg3, neg4] using c3072
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit162, neg0, unit160, unit159] using c2628
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit157] using c174
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, unit154] using c20
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit151 : (z 151 = true) := by
    simpa [unit153, unit103] using c2735
  have unit202 : (z 202 = true) := by
    simpa [unit152, unit203, unit204] using c2478
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit249, unit199] using c2231
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit248, unit198] using c2181
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, unit197, unit249] using c2188
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit247, unit145, unit197] using c2130
  have unit295 : (z 295 = true) := by
    simpa [neg3, unit297, unit245] using c2043
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, unit296, unit295] using c1995
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit291 : (z 291 = true) := by
    simpa [unit159, unit157, unit293, unit294, unit247, unit296, unit254, unit262, unit261, neg1, unit250, unit300, unit253, unit207, unit255, unit206, unit205, unit258, neg4, neg3, unit309] using c2689
  simpa [unit291, unit294, unit297, unit254, unit263, unit250, unit299, unit300, unit253, unit303, unit205, unit258, unit259, neg4, neg3, unit309] using c2588

theorem derive51_3074 (z : ℕ → Bool)
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 210 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 213 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg4, neg0, neg3] using c338
  have unit159 : (z 159 = true) := by
    simpa [neg5, neg0, neg2] using c286
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, neg3, unit162] using c381
  have unit163 : (z 163 = true) := by
    simpa [unit162, neg1] using c476
  simpa [unit161, unit162, neg6, unit163] using c431

theorem derive51_3075 (z : ℕ → Bool)
    (c3071 : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c3073 : (z 212 = true) ∨ (z 209 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c3074 : ¬ (z 210 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 213 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2667 : ¬ (z 208 = true) ∨ ¬ (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    : (z 209 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit213 : (z 213 = true) := by
    simpa [neg1, neg2, neg3] using c3071
  have unit214 : (z 214 = true) := by
    simpa [neg1, neg2, neg3] using c3068
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2, neg3] using c3064
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit259, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit212 : (z 212 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3073
  have unit264 : (z 264 = true) := by
    simpa [neg2, unit262, unit212] using c393
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit263, unit213] using c389
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit309, unit263] using c448
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit164 : (z 164 = true) := by
    simpa [neg1, unit215, unit214] using c537
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit164, unit211, unit212, unit262, neg0, unit213] using c3074
  have unit208 : (z 208 = true) := by
    simpa [neg0, unit210] using c233
  have unit160 : (z 160 = true) := by
    simpa [unit210, unit211, unit212] using c336
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit208, neg0, unit207, unit206, unit258] using c2667
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  simpa [unit162, unit163, unit214, unit164] using c481

theorem derive51_3076 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3075 : (z 209 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c3071 : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    : ¬ (z 212 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2, neg3] using c3064
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2, neg3] using c3075
  have unit261 : (z 261 = true) := by
    simpa [neg2, unit259, unit209] using c243
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit309, unit260] using c298
  have unit213 : (z 213 = true) := by
    simpa [neg1, neg2, neg3] using c3071
  have unit214 : (z 214 = true) := by
    simpa [neg1, neg2, neg3] using c3068
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2, neg0, unit262] using c396
  have unit266 : (z 266 = true) := by
    simpa [neg3, unit264, unit214] using c493
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg1, unit266, unit214] using c540
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit215, unit214, unit213] using c490
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg3, unit261, unit263] using c346
  simpa [unit211, neg0, unit263, unit213] using c389

theorem derive51_3077 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3064 : ¬ (z 259 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3068 : (z 214 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3071 : (z 213 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3075 : (z 209 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c3076 : ¬ (z 212 = true) ∨ (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg1] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg1, neg2] using c3064
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit214 : (z 214 = true) := by
    simpa [neg0, neg1, neg2] using c3068
  have unit213 : (z 213 = true) := by
    simpa [neg0, neg1, neg2] using c3071
  have unit209 : (z 209 = true) := by
    simpa [neg0, neg1, neg2] using c3075
  have unit261 : (z 261 = true) := by
    simpa [neg1, unit259, unit209] using c243
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit309, unit260] using c298
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg0, neg1, neg2] using c3076
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit213, unit214] using c439
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit212, unit264, unit262] using c395
  simpa [unit211, unit263, unit262, unit261] using c345

theorem derive51_3078 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg3, neg4] using c3058
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, neg1, neg0] using c290
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit209, unit259, neg0] using c244
  simpa [unit259, unit258, unit260] using c191

theorem derive51_3079 (z : ℕ → Bool)
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit259 : (z 259 = true) := by
    simpa [neg0, neg2] using c241
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  simpa [neg1, neg0, unit259, unit258] using c195

theorem derive51_3080 (z : ℕ → Bool)
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c3078 : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c3079 : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c2625 : ¬ (z 268 = true) ∨ (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    : (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 162 = true) ∨ (z 264 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg4, neg5] using c384
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg4] using c333
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit210, unit211, neg7, neg8] using c3078
  have unit216 : (z 216 = true) := by
    simpa [neg7, neg8] using c3077
  have unit309 : (z 309 = true) := by
    simpa [neg8, neg7] using c45
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, neg0, unit211] using c285
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, unit210] using c234
  have unit260 : (z 260 = true) := by
    simpa [unit208, unit261] using c3079
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg3, unit263] using c442
  have unit267 : (z 267 = true) := by
    simpa [neg7, unit265, neg6] using c543
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit265, neg5, neg6] using c488
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit267, neg6] using c590
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit309, neg1] using c598
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg8, unit217, unit267] using c646
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, neg2, neg5] using c432
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit268, unit269, neg1, unit265, neg5, neg4] using c2625
  simpa [unit160, unit159, unit161] using c325

theorem derive51_3081 (z : ℕ → Bool)
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c3078 : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3080 : (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 162 = true) ∨ (z 264 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit216 : (z 216 = true) := by
    simpa [neg3, neg4] using c3077
  have unit215 : (z 215 = true) := by
    simpa [neg2, unit216] using c534
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, neg1, neg2] using c439
  have unit162 : (z 162 = true) := by
    simpa [neg0, neg1, neg2] using c436
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, neg1] using c384
  have unit266 : (z 266 = true) := by
    simpa [neg4, unit264, neg2] using c493
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg0] using c333
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit210, unit211, neg3, neg4] using c3078
  have unit209 : (z 209 = true) := by
    simpa [unit266, unit162, unit264, neg0, neg1, unit215, neg3, neg4] using c3080
  have unit259 : (z 259 = true) := by
    simpa [neg3, unit261, unit209] using c243
  have unit159 : (z 159 = true) := by
    simpa [unit211, unit210, unit209] using c287
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit208 : (z 208 = true) := by
    simpa [unit210, unit209, unit259, unit258] using c2724
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg4, unit208, unit258] using c196
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, unit208, unit210] using c238
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, unit215, unit265] using c546
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, neg1] using c431
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c588
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  simpa [unit164, unit163, unit165] using c525

theorem derive51_3082 (z : ℕ → Bool)
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c3079 : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c681 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 168 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c1087 : (z 175 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1140 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 226 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c2386 : (z 201 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c1348 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 281 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2097 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 298 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1544 : (z 235 = true) ∨ (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    : (z 261 = true) ∨ ¬ (z 161 = true) ∨ (z 263 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg3, neg4] using c334
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg3] using c283
  have unit216 : (z 216 = true) := by
    simpa [neg6, neg7] using c3077
  have unit215 : (z 215 = true) := by
    simpa [neg5, unit216] using c534
  have unit309 : (z 309 = true) := by
    simpa [neg7, neg6] using c45
  have unit262 : (z 262 = true) := by
    simpa [neg0, neg2] using c341
  have unit259 : (z 259 = true) := by
    simpa [neg6, neg0, unit209] using c243
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, unit262] using c292
  have unit265 : (z 265 = true) := by
    simpa [unit262, neg0, neg3] using c2757
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg6, neg4, unit262] using c396
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, unit259] using c147
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  have unit208 : (z 208 = true) := by
    simpa [unit260, neg0] using c3079
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg6, unit215, unit265] using c546
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, neg4, neg5] using c438
  have unit266 : (z 266 = true) := by
    simpa [neg7, unit264, neg5] using c493
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit259, unit209] using c189
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, unit208] using c237
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c588
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, neg1, neg4] using c382
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit270 : (z 270 = true) := by
    simpa [neg6, unit268, unit218] using c693
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, unit216, unit218] using c638
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit162] using c2859
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit309, unit269] using c748
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit166, unit167, unit218] using c681
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit209] using c232
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg7, unit220, unit270] using c796
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c176
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg6, unit221, unit271] using c846
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c125
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit169, unit170, unit221] using c831
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit206] using c80
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit154, unit155] using c22
  have unit255 : (z 255 = true) := by
    simpa [unit154, unit205, unit206] using c32
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg6, unit224, unit274] using c996
  have unit225 : (z 225 = true) := by
    simpa [unit275, unit223, unit173] using c985
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit172, unit173, unit224] using c981
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, unit205] using c2536
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit154] using c2525
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit305, unit255] using c2489
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit226 : (z 226 = true) := by
    simpa [unit174, unit225, unit224] using c1037
  have unit304 : (z 304 = true) := by
    simpa [neg6, unit306, unit254] using c2493
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit254] using c2482
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit204, unit254] using c2732
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg7, unit253, unit305] using c2446
  have unit227 : (z 227 = true) := by
    simpa [unit175, unit226, unit225] using c1087
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, unit227] using c1131
  have unit278 : (z 278 = true) := by
    simpa [neg7, unit276, unit226] using c1093
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit304, unit254] using c2439
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg6, unit227, unit277] using c1146
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit278, unit226] using c1140
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c1176
  have unit251 : (z 251 = true) := by
    simpa [unit201, unit252, unit253] using c2386
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit302, unit200, unit252] using c2338
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit201, unit200, unit251] using c2332
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit229 : (z 229 = true) := by
    simpa [unit177, unit228, unit227] using c1187
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c1225
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit250, unit302, unit301] using c2295
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit230 : (z 230 = true) := by
    simpa [unit178, unit229, unit228] using c1237
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit230] using c1281
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit282 : (z 282 = true) := by
    simpa [neg6, unit280, unit230] using c1293
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit281, unit229] using c1290
  have unit232 : (z 232 = true) := by
    simpa [unit180, unit231, unit230] using c1337
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c1326
  have unit298 : (z 298 = true) := by
    simpa [neg6, unit300, unit248] using c2193
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit247 : (z 247 = true) := by
    simpa [unit299, unit249, unit197] using c2185
  have unit283 : (z 283 = true) := by
    simpa [unit282, unit309, unit281] using c1348
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit283, unit231] using c1390
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg7, unit232, unit282] using c1396
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c1375
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit297 : (z 297 = true) := by
    simpa [neg7, unit299, unit247] using c2143
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg6, unit233, unit283] using c1446
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit233] using c1431
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit284, unit182, unit232] using c1438
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c2075
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit309, unit298] using c2097
  have unit286 : (z 286 = true) := by
    simpa [unit285, unit284] using c1491
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c1476
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg6, unit245, unit297] using c2046
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c1525
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit235, unit285, unit286] using c1544
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c1533
  have unit237 : (z 237 = true) := by
    simpa [unit287, unit235, unit185] using c1585
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit287, unit286] using c1592
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit236] using c1581
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit238 : (z 238 = true) := by
    simpa [unit186, unit237, unit236] using c1637
  have unit292 : (z 292 = true) := by
    simpa [neg6, unit294, unit242] using c1893
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit290 : (z 290 = true) := by
    simpa [neg7, unit288, unit238] using c1693
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg7, unit241, unit293] using c1846
  simpa [unit291, unit290, unit292] using c1792

theorem derive51_3083 (z : ℕ → Bool)
    (c3081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c3082 : (z 261 = true) ∨ ¬ (z 161 = true) ∨ (z 263 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    : (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit212 : (z 212 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3081
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg0, unit212, neg1] using c389
  have unit161 : (z 161 = true) := by
    simpa [neg0, unit212, neg1] using c386
  have unit261 : (z 261 = true) := by
    simpa [unit161, unit263, neg0, unit212, neg2, neg3, neg4] using c3082
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit261, neg3, neg4] using c3058
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg0, unit263, unit261] using c345
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit262, unit261, unit309] using c298
  simpa [unit259, unit258, unit260] using c191

theorem derive51_3084 (z : ℕ → Bool)
    (c3083 : (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c339 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 212 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c2664 : (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 162 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit211 : (z 211 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3083
  have unit212 : (z 212 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3081
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg3, neg4] using c3058
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg4, unit211, neg0] using c346
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, neg1] using c388
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit262 : (z 262 = true) := by
    simpa [neg0, unit309, unit260] using c298
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit260, neg0] using c244
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg3, unit212, unit262] using c396
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit262, unit212] using c339
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, neg2] using c438
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit260, unit210] using c239
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit211, unit162] using c2664
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit161] using c2737
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit259, unit207, unit209] using c188
  simpa [unit157, unit156, unit158] using c175

theorem derive51_3085 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c2664 : (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 162 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2565 : ¬ (z 264 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true) ∨ (z 266 = true) ∨ (z 267 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    : (z 259 = true) ∨ (z 161 = true) ∨ (z 164 = true) ∨ (z 266 = true) ∨ ¬ (z 264 = true) ∨ (z 261 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit309 : (z 309 = true) := by
    simpa [neg10, neg9] using c45
  have unit263 : (z 263 = true) := by
    simpa [neg10, neg5, neg6] using c343
  have unit265 : (z 265 = true) := by
    simpa [neg4, unit309, unit263] using c448
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, unit265] using c542
  have unit216 : (z 216 = true) := by
    simpa [neg9, neg10] using c3077
  have unit256 : (z 256 = true) := by
    simpa [neg0] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg0, unit309] using c2697
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg9, neg0, neg5] using c243
  have unit217 : (z 217 = true) := by
    simpa [neg0, unit216, unit267, neg3] using c2719
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, neg8, unit217] using c588
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit163 : (z 163 = true) := by
    simpa [neg2, unit165] using c525
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg1, neg7, unit163] using c431
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg1, neg6, unit162] using c2664
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit159, unit209, neg6] using c286
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg10, unit205, unit257] using c42
  have unit253 : (z 253 = true) := by
    simpa [neg4, unit216, unit217, neg3, unit267, unit205, unit258, neg0, neg10, neg9, unit309] using c2565
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, neg0, unit306, neg10, neg9, unit309] using c2564
  simpa [neg10, unit303, unit305, unit253] using c2443

theorem derive51_3086 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c3060 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit209 : (z 209 = true) := by
    simpa [neg3, neg2, neg0] using c245
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg4, neg1, neg3, neg0, neg5] using c3060
  simpa [neg6, unit208, unit258, neg2] using c196

theorem derive51_3087 (z : ℕ → Bool)
    (c3083 : (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3084 : ¬ (z 261 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c3081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c3086 : ¬ (z 259 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c3085 : (z 259 = true) ∨ (z 161 = true) ∨ (z 164 = true) ∨ (z 266 = true) ∨ ¬ (z 264 = true) ∨ (z 261 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 260 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit211 : (z 211 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3083
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3084
  have unit263 : (z 263 = true) := by
    simpa [neg4, unit261, unit211] using c343
  have unit212 : (z 212 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3081
  have unit216 : (z 216 = true) := by
    simpa [neg3, neg4] using c3077
  have unit215 : (z 215 = true) := by
    simpa [neg2, unit216] using c534
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg3] using c45
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, neg0] using c292
  have unit264 : (z 264 = true) := by
    simpa [neg3, unit262, unit212] using c393
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg4, neg2, unit264] using c496
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit309, unit263] using c448
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, neg2, unit216] using c538
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit268, neg0, unit261, unit215, neg3, neg4] using c3086
  have unit217 : (z 217 = true) := by
    simpa [unit259, unit216, unit267, unit266] using c2719
  have unit161 : (z 161 = true) := by
    simpa [unit259, unit164, unit266, unit264, unit261, unit211, neg1, unit215, neg3, neg4] using c3085
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c588
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c525
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit163] using c426
  simpa [unit164, unit163, neg2, unit162] using c482

theorem derive51_3088 (z : ℕ → Bool)
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c3081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3083 : (z 211 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3084 : ¬ (z 261 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c3087 : ¬ (z 260 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3079 : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c339 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 212 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    : ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3] using c3077
  have unit215 : (z 215 = true) := by
    simpa [neg1, unit216] using c534
  have unit212 : (z 212 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3081
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3083
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3084
  have unit263 : (z 263 = true) := by
    simpa [neg3, unit261, unit211] using c343
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3087
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c241
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit208 : (z 208 = true) := by
    simpa [unit260, unit261] using c3079
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2, unit212, unit262] using c396
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit262, unit212] using c339
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, unit208, unit210] using c238
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, neg1] using c438
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c288
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit265, neg0, unit215] using c488
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  simpa [unit162, unit161, unit163] using c425

theorem derive51_3089 (z : ℕ → Bool)
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c3088 : ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3086 : ¬ (z 259 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true) ∨ ¬ (z 215 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c3070 : ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2667 : ¬ (z 208 = true) ∨ ¬ (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    : (z 261 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3] using c3077
  have unit215 : (z 215 = true) := by
    simpa [neg1, unit216] using c534
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg1, neg2, neg3] using c3088
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, neg1, unit215] using c489
  have unit267 : (z 267 = true) := by
    simpa [neg2, unit265, unit215] using c543
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, neg1] using c434
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit263 : (z 263 = true) := by
    simpa [neg3, neg0, unit211] using c343
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit309, unit263] using c448
  have unit266 : (z 266 = true) := by
    simpa [neg3, unit264, neg1] using c493
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit212, unit264, unit263] using c395
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit309, unit266] using c598
  have unit260 : (z 260 = true) := by
    simpa [neg0, unit262] using c291
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit268, unit260, neg0, unit215, neg2, neg3] using c3086
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, unit259, neg0] using c243
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212, unit259, neg2, neg3] using c3070
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit262, unit210, unit212] using c335
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit208, unit209, unit207, unit206, unit258] using c2667
  have unit157 : (z 157 = true) := by
    simpa [unit209, unit208, unit207] using c187
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c275
  simpa [unit156, unit157, unit208, unit158] using c181

theorem derive51_3090 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3088 : ¬ (z 213 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3089 : (z 261 = true) ∨ ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c3069 : ¬ (z 209 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg1] using c45
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, neg1, neg2] using c3088
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, neg0] using c434
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit261 : (z 261 = true) := by
    simpa [neg0, neg1, neg2] using c3089
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit261, neg1, neg2] using c3058
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit212, unit259, unit309, neg1] using c3069
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  simpa [unit209, unit259, unit260, unit261] using c244

theorem derive51_3091 (z : ℕ → Bool)
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c3069 : ¬ (z 209 = true) ∨ ¬ (z 211 = true) ∨ (z 212 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c3065 : ¬ (z 209 = true) ∨ (z 164 = true) ∨ (z 266 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2566 : ¬ (z 209 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2247 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 301 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c681 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 168 = true))
    (c2239 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 250 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c737 : (z 168 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c898 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 272 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c2958 : ¬ (z 300 = true) ∨ ¬ (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 299 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c3035 : ¬ (z 242 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1240 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1639 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 238 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1498 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 284 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg2, neg3] using c3090
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3] using c3077
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg2, neg3] using c3058
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg3, neg1, neg0] using c346
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit262 : (z 262 = true) := by
    simpa [neg0, unit309, unit260] using c298
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit260, neg0] using c244
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg1] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit209, neg1, unit259, unit309, neg2] using c3069
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c441
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit260, unit210] using c239
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit259, unit207, unit209] using c188
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c125
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg2, unit218, unit268] using c696
  have unit269 : (z 269 = true) := by
    simpa [neg3, unit267, unit217] using c643
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg3, unit205, unit257] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit206] using c80
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit159] using c325
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, unit259, unit306, neg3, neg2, unit309] using c2564
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit154, unit155] using c22
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit263, unit161, neg1] using c388
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg3, unit303, unit305] using c2443
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, unit205] using c2536
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit154] using c2525
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : (z 164 = true) := by
    simpa [unit209, unit266, unit212, unit213, unit259, unit309, neg2] using c3065
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit250 : (z 250 = true) := by
    simpa [unit209, unit253, unit302, unit205, unit258, unit259] using c2566
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit254] using c2482
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit204, unit254] using c2732
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c588
  have unit300 : (z 300 = true) := by
    simpa [neg3, unit302, unit250] using c2293
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit309, unit301] using c2247
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit301, unit251] using c2289
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit201, unit200, unit251] using c2332
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit166, unit167, unit218] using c681
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit300, unit250] using c2239
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit220 : (z 220 = true) := by
    simpa [unit168, unit219, unit218] using c737
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit299, unit249] using c2189
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg2, unit248, unit300] using c2196
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit221 : (z 221 = true) := by
    simpa [unit169, unit220, unit219] using c787
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg3, unit247, unit299] using c2146
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit169, unit170, unit221] using c831
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit273 : (z 273 = true) := by
    simpa [neg2, unit271, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit309, unit272] using c898
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit245 : (z 245 = true) := by
    simpa [unit300, unit250, neg2, unit309, unit299, unit298, unit246] using c2958
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c2075
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg3, unit223, unit273] using c946
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit295 : (z 295 = true) := by
    simpa [neg2, unit297, unit245] using c2043
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit172, unit173, unit224] using c981
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg3, unit244, unit296] using c1996
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg2, unit227, unit277] using c1146
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, unit227] using c1131
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit191, unit294, unit244] using c3035
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit226, unit176] using c1135
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c1176
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit229 : (z 229 = true) := by
    simpa [unit177, unit228, unit227] using c1187
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c1225
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit281 : (z 281 = true) := by
    simpa [neg3, unit279, unit229] using c1243
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit280, unit228] using c1240
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit230] using c1281
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, unit188] using c1735
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit239] using c1732
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg2, unit230, unit280] using c1296
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit281, unit229] using c1290
  have unit232 : (z 232 = true) := by
    simpa [unit180, unit231, unit230] using c1337
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c1326
  have unit237 : (z 237 = true) := by
    simpa [unit187, unit238, unit239] using c1686
  have unit288 : (z 288 = true) := by
    simpa [neg3, unit290, unit238] using c1693
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit282] using c1391
  have unit233 : (z 233 = true) := by
    simpa [unit181, unit232, unit231] using c1387
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit288, unit238] using c1639
  have unit285 : (z 285 = true) := by
    simpa [neg2, unit283, unit233] using c1443
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg2, unit236, unit288] using c1596
  simpa [unit286, unit285, unit309, unit284] using c1498

theorem derive51_3092 (z : ℕ → Bool)
    (c3067 : (z 209 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    : ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) ∨ (z 214 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit213 : (z 213 = true) := by
    simpa [neg2, neg0, neg3, neg4] using c3067
  have unit264 : (z 264 = true) := by
    simpa [neg6, neg1, neg0] using c393
  simpa [neg5, unit213, unit264, neg0] using c440

theorem derive51_3093 (z : ℕ → Bool)
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit213 : (z 213 = true) := by
    simpa [neg0, neg2] using c433
  simpa [neg0, neg1, unit213] using c384

theorem derive51_3094 (z : ℕ → Bool)
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3091 : ¬ (z 261 = true) ∨ ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c339 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 212 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c3079 : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3090
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, neg2] using c3091
  have unit263 : (z 263 = true) := by
    simpa [neg2, unit261, neg0] using c343
  have unit212 : (z 212 = true) := by
    simpa [neg0, unit214] using c3093
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit263, neg0] using c390
  have unit162 : (z 162 = true) := by
    simpa [unit214, unit213, unit212] using c437
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, unit213, unit212] using c440
  have unit262 : (z 262 = true) := by
    simpa [neg1, unit264, unit212] using c393
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit210 : (z 210 = true) := by
    simpa [neg0, unit262, unit212] using c339
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c241
  have unit208 : (z 208 = true) := by
    simpa [unit260, unit261] using c3079
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, unit208, unit210] using c238
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, neg0] using c288
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, neg0] using c331
  simpa [unit161, unit160, unit162] using c376

theorem derive51_3095 (z : ℕ → Bool)
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    : ¬ (z 213 = true) ∨ ¬ (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 217 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit212 : (z 212 = true) := by
    simpa [neg4, neg2] using c333
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg5, neg0] using c484
  have unit162 : (z 162 = true) := by
    simpa [neg5, neg0, unit212] using c437
  have unit161 : (z 161 = true) := by
    simpa [neg4, unit212, neg0] using c386
  have unit165 : (z 165 = true) := by
    simpa [unit215, neg6, neg3] using c586
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit212, unit162] using c381
  have unit163 : (z 163 = true) := by
    simpa [unit162, neg0, unit161] using c432
  have unit159 : (z 159 = true) := by
    simpa [neg1, unit160] using c276
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg2, neg1, unit160] using c280
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit165] using c526
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit215, unit163, unit165] using c530
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg4, unit159, unit161] using c330
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg5, unit162, unit164] using c480
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit162, unit110] using c424
  simpa [unit112, unit111, unit113] using c467

theorem derive51_3096 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3079 : (z 260 = true) ∨ (z 208 = true) ∨ (z 261 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c3095 : ¬ (z 213 = true) ∨ ¬ (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 217 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c532 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 163 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit218 : (z 218 = true) := by
    simpa [neg3] using c2890
  have unit217 : (z 217 = true) := by
    simpa [neg6, unit218] using c634
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit262 : (z 262 = true) := by
    simpa [neg2, neg0] using c291
  have unit208 : (z 208 = true) := by
    simpa [neg0, neg2] using c3079
  have unit265 : (z 265 = true) := by
    simpa [unit262, neg2, neg4] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg4, neg2, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg5, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg3, unit258, unit265, unit266] using c2727
  have unit158 : (z 158 = true) := by
    simpa [unit210, neg1, unit208] using c237
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit158, unit210, unit217, neg4, neg5, neg6] using c3095
  have unit215 : (z 215 = true) := by
    simpa [neg5, unit213] using c483
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, neg4, unit213] using c385
  have unit164 : (z 164 = true) := by
    simpa [neg5, unit215, neg6] using c536
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c588
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit215] using c532
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c476
  simpa [unit162, unit161, unit163] using c425

theorem derive51_3097 (z : ℕ → Bool)
    (c3094 : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c3058 : ¬ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c2881 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    : ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1, neg2] using c3094
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3090
  have unit216 : (z 216 = true) := by
    simpa [neg1, neg2] using c3077
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg1] using c45
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg0] using c147
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, neg2] using c3058
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit209 : (z 209 = true) := by
    simpa [unit206, neg0] using c3059
  have unit260 : (z 260 = true) := by
    simpa [unit209, unit261, neg0, unit211, unit214, unit216] using c3096
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2, unit258, unit260] using c196
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit260] using c239
  have unit264 : (z 264 = true) := by
    simpa [unit262, unit263, unit208, neg0] using c2881
  have unit265 : (z 265 = true) := by
    simpa [unit208, neg0] using c2886
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit264, unit212] using c440
  have unit266 : (z 266 = true) := by
    simpa [unit214, unit265, unit264] using c495
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  simpa [unit214, unit215, unit266, unit216] using c539

theorem derive51_3098 (z : ℕ → Bool)
    (c3097 : ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3094 : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3077 : (z 216 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3078 : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    : ¬ (z 261 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2] using c3097
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg1] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1, neg2] using c3094
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3090
  have unit216 : (z 216 = true) := by
    simpa [neg1, neg2] using c3077
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, unit211, neg1, neg2] using c3078
  have unit262 : (z 262 = true) := by
    simpa [neg0, unit309, unit260] using c298
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit263 : (z 263 = true) := by
    simpa [unit211, unit262, neg0] using c345
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg1, unit212, unit262] using c396
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  simpa [unit214, unit215, unit266, unit216] using c539

theorem derive51_3099 (z : ℕ → Bool)
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c2659 : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c2658 : (z 109 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 212 = true) ∨ (z 162 = true))
    : ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ (z 162 = true) ∨ (z 212 = true) ∨ (z 208 = true) ∨ (z 159 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit161 : (z 161 = true) := by
    simpa [neg5, neg0] using c2737
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg0, neg1, neg4, neg5] using c2659
  simpa [unit109, unit161, neg1, neg4, neg5, neg3, neg2] using c2658

theorem derive51_3102 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3097 : ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c3098 : ¬ (z 261 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c3094 : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2689 : (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2588 : ¬ (z 291 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 294 = true) ∨ (z 247 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : (z 309 = true) := by
    simpa [neg3, neg2] using c45
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg2, neg3] using c3097
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg2, neg3] using c3098
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, unit259, unit261] using c243
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg3] using c3094
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit211] using c283
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg3, unit205, unit257] using c42
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, unit259, unit306, neg3, neg2, unit309] using c2564
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg3, unit303, unit305] using c2443
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, unit204, unit205] using c2538
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, neg3, neg2] using c2698
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit250, unit302, unit301] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c2191
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg1, unit299, unit298] using c2145
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg0, unit295] using c1942
  have unit291 : (z 291 = true) := by
    simpa [unit159, unit157, unit293, neg0, neg1, unit296, unit254, unit262, unit261, unit209, unit250, unit300, unit253, unit207, unit255, unit206, unit205, unit258, neg3, neg2, unit309] using c2689
  simpa [unit291, neg0, unit297, unit254, unit263, unit250, unit299, unit300, unit253, unit303, unit205, unit258, unit259, neg3, neg2, unit309] using c2588

theorem derive51_3103 (z : ℕ → Bool)
    (c3097 : ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c3098 : ¬ (z 261 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c3094 : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3092 : ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) ∨ (z 214 = true) ∨ (z 308 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c3099 : ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ (z 162 = true) ∨ (z 212 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2674 : ¬ (z 198 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 300 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3102 : (z 294 = true) ∨ (z 247 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2038 : (z 296 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    : (z 247 = true) ∨ (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, neg2] using c3097
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg1] using c45
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, neg2] using c3098
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg1, unit259, unit261] using c243
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1, neg2] using c3094
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit211] using c283
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, neg2, neg1] using c2698
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg2, unit205, unit257] using c42
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, unit204, unit205] using c2538
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3090
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit262, unit209, unit260, unit259, unit214, neg1] using c3092
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c435
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit162, unit212, unit208, unit159] using c3099
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit107 : (z 107 = true) := by
    simpa [unit162, unit106, unit160, unit211, unit159] using c2673
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit157, unit107] using c173
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit156, unit106] using c123
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit155, unit105] using c71
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit154, unit104] using c19
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit204, unit103] using c2523
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit254, unit152, unit204] using c2480
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, unit259, unit306, neg2, neg1, unit309] using c2564
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg2, unit303, unit305] using c2443
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit250, unit302, unit301] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c2191
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg0, unit299, unit298] using c2145
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit151, unit249, unit201, neg0, unit250, unit300] using c2674
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit198, unit250, unit249] using c2237
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit246 : (z 246 = true) := by
    simpa [neg0, unit248] using c2133
  have unit294 : (z 294 = true) := by
    simpa [neg0, neg1, neg2] using c3102
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit295, unit294] using c1995
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit246] using c2034
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2038
  have unit195 : (z 195 = true) := by
    simpa [neg0, unit246, unit245] using c2087
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit246] using c2081
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit198] using c2175
  simpa [unit196, unit195, unit197] using c2126

theorem derive51_3104 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3090 : ¬ (z 214 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3094 : ¬ (z 211 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c3097 : ¬ (z 259 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c3098 : ¬ (z 261 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c3092 : ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) ∨ (z 214 = true) ∨ (z 308 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3099 : ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ (z 162 = true) ∨ (z 212 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c3103 : (z 247 = true) ∨ (z 308 = true) ∨ (z 307 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    : (z 308 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit309 : (z 309 = true) := by
    simpa [neg1, neg0] using c45
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg0, neg1] using c3090
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, neg1] using c3094
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg1] using c3097
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit309] using c2697
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1] using c3098
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, unit259, unit261] using c243
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit211] using c283
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit262, unit209, unit260, unit259, unit214, neg0] using c3092
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c435
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, unit205, unit257] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit258, unit259, unit306, neg1, neg0, unit309] using c2564
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg1, unit303, unit305] using c2443
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, neg1, neg0] using c2698
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, unit204, unit205] using c2538
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit250, unit302, unit301] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit162, unit212, unit208, unit159] using c3099
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit107 : (z 107 = true) := by
    simpa [unit162, unit106, unit160, unit211, unit159] using c2673
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit157, unit107] using c173
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit156, unit106] using c123
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit155, unit105] using c71
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit154, unit104] using c19
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit204, unit103] using c2523
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit254, unit152, unit204] using c2480
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg1] using c3103
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit249] using c2184
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit299, unit247, unit249] using c2188
  have unit198 : (z 198 = true) := by
    simpa [unit250, unit249, unit248] using c2237
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit249] using c2231
  simpa [unit199, unit198, unit200] using c2276

theorem derive51_3105 (z : ℕ → Bool)
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    : ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit248 : (z 248 = true) := by
    simpa [neg3, neg0] using c2184
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg2, neg3, neg0] using c2188
  have unit198 : (z 198 = true) := by
    simpa [neg4, neg0, unit248] using c2237
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, neg0] using c2231
  have unit200 : (z 200 = true) := by
    simpa [unit199, neg1] using c2325
  simpa [unit199, unit198, unit200] using c2276

theorem derive51_3106 (z : ℕ → Bool)
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ (z 201 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit304 : (z 304 = true) := by
    simpa [neg3, neg4] using c2391
  have unit308 : (z 308 = true) := by
    simpa [neg6] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit308] using c46
  have unit252 : (z 252 = true) := by
    simpa [neg4, neg5, neg0] using c2335
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg2, neg0] using c2376
  have unit253 : (z 253 = true) := by
    simpa [neg2, unit252, neg1] using c2387
  have unit203 : (z 203 = true) := by
    simpa [unit202, neg2] using c2425
  have unit305 : (z 305 = true) := by
    simpa [neg6, neg3, unit253] using c2443
  have unit254 : (z 254 = true) := by
    simpa [unit202, unit253, unit252] using c2437
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit308, unit304] using c2498
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit305, unit253] using c2490
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit254] using c2481
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit306, unit254] using c2540
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit309, unit255, unit305] using c2546
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit204, unit203] using c2526
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg6, unit205, unit306] using c42
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit204] using c21
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit257, unit155, unit205] using c86
  simpa [unit207, unit257, unit258, unit259] using c144

theorem derive51_3107 (z : ℕ → Bool)
    (c40 : (z 205 = true) ∨ (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, neg2, neg1] using c40
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  simpa [unit257, neg1, unit258] using c90

theorem derive51_3108 (z : ℕ → Bool)
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3105 : ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c3106 : ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ (z 201 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    : (z 201 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit304 : (z 304 = true) := by
    simpa [neg1, neg2] using c2391
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, neg3, neg4, neg5] using c3105
  have unit251 : (z 251 = true) := by
    simpa [neg5, unit249] using c2283
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg5] using c2233
  have unit197 : (z 197 = true) := by
    simpa [unit249, unit248, neg4] using c2187
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit251, neg0, neg1, neg2, neg5, neg6] using c3106
  have unit199 : (z 199 = true) := by
    simpa [unit200, neg0] using c2325
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit200, neg5, unit251] using c2336
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit197, unit249, unit199, unit200] using c2796
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c2226
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit249, unit197, unit199] using c2230
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit148 : (z 148 = true) := by
    simpa [unit200, unit199, unit198] using c2279
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit253, neg1, unit304] using c2444
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit147, unit148, unit199] using c2273
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit149] using c2367
  have unit203 : (z 203 = true) := by
    simpa [unit253, neg0, unit151] using c2427
  have unit255 : (z 255 = true) := by
    simpa [unit305, unit253, unit203] using c2485
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit254, neg5, unit253, neg2, unit255, unit306] using c2567
  simpa [unit205, unit256, unit306] using c3107

theorem derive51_3109 (z : ℕ → Bool)
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    : ¬ (z 256 = true) ∨ (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit306 : (z 306 = true) := by
    simpa [neg1, neg0] using c3107
  have unit305 : (z 305 = true) := by
    simpa [neg2, unit306] using c2492
  have unit253 : (z 253 = true) := by
    simpa [neg3, neg2, unit305] using c2444
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg4, unit305, neg0] using c2546
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit305, unit253] using c2490
  simpa [unit255, unit254, neg1] using c2533

theorem derive51_3110 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3109 : ¬ (z 256 = true) ∨ (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, neg1, neg2, unit309] using c3109
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit306 : (z 306 = true) := by
    simpa [unit259, unit308] using c2561
  have unit305 : (z 305 = true) := by
    simpa [neg1, unit306] using c2492
  have unit255 : (z 255 = true) := by
    simpa [unit256, unit306, unit305] using c2545
  have unit253 : (z 253 = true) := by
    simpa [neg2, neg1, unit305] using c2444
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg0, unit255, unit306] using c2540
  simpa [unit254, unit253, unit255] using c2484

theorem derive51_3111 (z : ℕ → Bool)
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2139 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 248 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1897 : (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 294 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1586 : (z 185 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1043 : (z 309 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 225 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true))
    (c1090 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 225 = true))
    (c1297 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 282 = true))
    (c1140 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 226 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    : (z 256 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit205 : (z 205 = true) := by
    simpa [neg2, neg3, neg8] using c3110
  have unit297 : (z 297 = true) := by
    simpa [neg8, neg5, neg6] using c2143
  have unit308 : (z 308 = true) := by
    simpa [neg8] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg8, unit308] using c46
  have unit259 : (z 259 = true) := by
    simpa [neg0] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit306 : (z 306 = true) := by
    simpa [unit259, unit308] using c2561
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, unit308, unit258] using c95
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit305 : (z 305 = true) := by
    simpa [neg2, unit306] using c2492
  have unit255 : (z 255 = true) := by
    simpa [neg0, unit306, unit305] using c2545
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit257, unit205, unit207] using c86
  have unit253 : (z 253 = true) := by
    simpa [neg3, neg2, unit305] using c2444
  have unit154 : ¬ (z 154 = true) := by
    simpa [neg0, unit255, unit206] using c34
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg3, neg1, unit253] using c2388
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c73
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg8, unit208, unit258] using c196
  have unit249 : (z 249 = true) := by
    simpa [neg7, unit251] using c2283
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit207] using c131
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit248 : (z 248 = true) := by
    simpa [neg6, unit249] using c2184
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg5, neg6, unit249] using c2188
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c176
  have unit159 : (z 159 = true) := by
    simpa [unit157, unit156] using c2896
  have unit198 : (z 198 = true) := by
    simpa [neg7, unit249, unit248] using c2237
  have unit246 : (z 246 = true) := by
    simpa [neg6, neg4, unit248] using c2139
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit210 : (z 210 = true) := by
    simpa [unit158, unit209, unit208] using c237
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, neg6] using c2089
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit309, unit246, neg4] using c2096
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit196, unit195, unit246] using c2082
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit266 : (z 266 = true) := by
    simpa [unit210, unit259, unit258, unit265] using c2727
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit244 : (z 244 = true) := by
    simpa [unit194, unit245, unit246] using c2036
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit308, unit265] using c548
  have unit214 : (z 214 = true) := by
    simpa [unit264, unit212, unit162] using c435
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : (z 293 = true) := by
    simpa [unit309, unit295, unit243] using c1943
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, unit243] using c1932
  have unit216 : (z 216 = true) := by
    simpa [unit164, unit215, unit214] using c537
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit308, unit294] using c1897
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit309, unit216, unit266] using c596
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit216] using c581
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg8, unit241, unit293] using c1846
  have unit240 : (z 240 = true) := by
    simpa [unit190, unit241, unit242] using c1836
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg8, unit217, unit267] using c646
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit190, unit189, unit240] using c1782
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit219 : (z 219 = true) := by
    simpa [unit167, unit218, unit217] using c687
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, unit219] using c731
  have unit236 : (z 236 = true) := by
    simpa [unit288, unit238, unit186] using c1635
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit309, unit237, unit289] using c1646
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, unit237] using c1632
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg8, unit220, unit270] using c796
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c825
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit235 : (z 235 = true) := by
    simpa [unit185, unit236, unit237] using c1586
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit234 : (z 234 = true) := by
    simpa [unit184, unit235, unit236] using c1536
  have unit285 : (z 285 = true) := by
    simpa [neg8, unit287, unit235] using c1543
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit171, unit222] using c881
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, unit286] using c1496
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit184, unit183, unit234] using c1482
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit285, unit235] using c1489
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit309, unit275, unit225] using c1043
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit232 : (z 232 = true) := by
    simpa [unit182, unit233, unit234] using c1436
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c1391
  have unit231 : (z 231 = true) := by
    simpa [unit181, unit232, unit233] using c1386
  have unit226 : (z 226 = true) := by
    simpa [unit276, unit224, unit174] using c1035
  have unit281 : (z 281 = true) := by
    simpa [unit309, unit283, unit231] using c1343
  have unit278 : (z 278 = true) := by
    simpa [neg8, unit276, unit226] using c1093
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit277, unit225] using c1090
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit308, unit282] using c1297
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit278, unit226] using c1140
  simpa [unit309, unit228, unit278, unit280] using c1196

theorem derive51_3112 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : (z 257 = true) ∨ ¬ (z 256 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2693
  simpa [neg0, neg1, unit258] using c90

theorem derive51_3113 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3108 : (z 201 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c3111 : (z 256 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2280 : (z 250 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2323 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 150 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit298 : (z 298 = true) := by
    simpa [neg0, neg2] using c2191
  have unit301 : (z 301 = true) := by
    simpa [neg2, neg0] using c2241
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, neg2, unit301] using c2294
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit201 : (z 201 = true) := by
    simpa [unit303, unit302, neg0, neg1, neg3, neg4] using c3108
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg4] using c3110
  have unit256 : (z 256 = true) := by
    simpa [unit201, unit304, unit303, unit298, neg0, neg1, neg3, neg4] using c3111
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, unit205, unit257] using c42
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit303, unit305] using c2443
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, unit201] using c2385
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit251] using c2284
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg3, unit253, unit302, unit255, unit205, unit306] using c2567
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg3] using c2233
  have unit197 : (z 197 = true) := by
    simpa [unit249, unit248, neg1] using c2187
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit204 : (z 204 = true) := by
    simpa [unit254, unit255, unit205] using c2536
  have unit200 : (z 200 = true) := by
    simpa [neg3, unit251, unit252] using c2336
  have unit203 : (z 203 = true) := by
    simpa [unit252, unit204, neg3, unit253, unit303] using c2691
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, unit201] using c2331
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit252, unit200] using c2382
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, unit201, unit203] using c2430
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c2226
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit249, unit197, unit199] using c2230
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit254, unit202, unit204] using c2480
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg3, unit198, unit200] using c2280
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit200, unit150] using c2323
  simpa [unit148, unit147, unit149] using c2267

theorem derive51_3114 (z : ℕ → Bool)
    (c2497 : (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 306 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    : ¬ (z 305 = true) ∨ (z 304 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, neg0, neg2] using c2497
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, neg2] using c2561
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit306, neg0] using c2542
  simpa [unit256, unit259] using c2557

theorem derive51_3115 (z : ℕ → Bool)
    (c2347 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 303 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c3114 : ¬ (z 305 = true) ∨ (z 304 = true) ∨ ¬ (z 308 = true))
    : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg0, neg1, neg2] using c2347
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, neg1] using c2392
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c2441
  simpa [unit305, unit304, neg2] using c3114

theorem derive51_3116 (z : ℕ → Bool)
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c3115 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true))
    : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit302 : (z 302 = true) := by
    simpa [neg0, neg1] using c2291
  simpa [neg0, unit302, neg2] using c3115

theorem derive51_3117 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3113 : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 305 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit301 : (z 301 = true) := by
    simpa [neg1, unit308] using c3116
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, neg1, unit301] using c2294
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg3] using c3110
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit301] using c2242
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, neg1, neg2, neg3] using c3113
  have unit306 : (z 306 = true) := by
    simpa [neg0, unit308, unit304] using c2498
  have unit253 : (z 253 = true) := by
    simpa [unit303, unit304, neg0] using c2444
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, unit205, unit306] using c42
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit256, unit306, neg0] using c2545
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit257, unit205, unit207] using c86
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit304, unit254] using c2439
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit256, unit255, unit206] using c34
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit154, unit204, unit255] using c2532
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c2425
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit202, unit201, unit252] using c2382
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit303, unit201, unit253] using c2388
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit249 : (z 249 = true) := by
    simpa [neg2, unit251] using c2283
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit248 : (z 248 = true) := by
    simpa [neg1, neg2, unit198] using c2235
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit199, unit198, unit249] using c2232
  simpa [unit197, unit247, unit248, unit249] using c2186

theorem derive51_3118 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3117 : ¬ (z 305 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3113 : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c479 : (z 112 = true) ∨ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c485 : (z 265 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c532 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 163 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1774 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 137 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c744 : (z 219 = true) ∨ (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1624 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 134 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true))
    (c1528 : (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1188 : (z 279 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    : ¬ (z 201 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit301 : (z 301 = true) := by
    simpa [neg1, unit308] using c3116
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, neg1, unit301] using c2294
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, neg2, neg3] using c3117
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg3] using c3110
  have unit257 : (z 257 = true) := by
    simpa [neg3, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg3, unit303, unit305] using c2443
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg2, unit253, unit302, unit255, unit205, unit306] using c2567
  have unit204 : (z 204 = true) := by
    simpa [unit254, unit255, unit205] using c2536
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit203 : (z 203 = true) := by
    simpa [unit252, unit204, neg2, unit253, unit303] using c2691
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit255, unit203] using c2532
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit205, unit204] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit259, unit157, unit207] using c188
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg3, unit211, unit261] using c346
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit301] using c2242
  have unit298 : (z 298 = true) := by
    simpa [unit299, neg1] using c2191
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, neg1, neg2, neg3] using c3113
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, neg0] using c2385
  have unit202 : (z 202 = true) := by
    simpa [neg0, unit203] using c2426
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, neg0, unit203] using c2430
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit251] using c2284
  have unit200 : (z 200 = true) := by
    simpa [neg2, unit251, unit252] using c2336
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit254, unit202, unit204] using c2480
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit151] using c2467
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg2] using c2233
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit299, unit247, unit249] using c2185
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, neg0] using c2331
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit152, unit153, unit204] using c2523
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, neg0] using c2374
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit153] using c14
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  have unit198 : (z 198 = true) := by
    simpa [unit148, unit199, unit200] using c2278
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit156] using c123
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit159 : (z 159 = true) := by
    simpa [unit107, unit158, unit157] using c229
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit160, unit210, unit211] using c336
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit193 : (z 193 = true) := by
    simpa [unit143, unit194, unit195] using c2028
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c384
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit211] using c3093
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit161, unit111] using c427
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit294 : (z 294 = true) := by
    simpa [neg3, unit296, unit244] using c1993
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, unit263, unit264] using c444
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, unit214, unit264] using c496
  have unit164 : (z 164 = true) := by
    simpa [unit112, unit163, unit162] using c479
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit215 : (z 215 = true) := by
    simpa [unit265, unit213, unit163] using c485
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, unit164, unit214] using c538
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit215, unit163] using c532
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit190 : (z 190 = true) := by
    simpa [unit140, unit191, unit192] using c1878
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit216, unit114, unit164] using c580
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : (z 189 = true) := by
    simpa [unit139, unit190, unit191] using c1828
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit216] using c633
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, unit189] using c1774
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1718
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit169 : (z 169 = true) := by
    simpa [unit219, unit167, unit117] using c727
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1667
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit219, unit269, unit270] using c744
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit186] using c1624
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit236, unit186] using c1581
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit274 : (z 274 = true) := by
    simpa [unit309, unit272, unit222] using c893
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit171] using c873
  have unit183 : (z 183 = true) := by
    simpa [unit133, unit184, unit185] using c1528
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c1517
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg3, unit223, unit273] using c946
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c918
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit286, unit236, unit237, unit186] using c2770
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit234, unit132, unit184] using c1480
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit225, unit123, unit173] using c1030
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit176, unit226, unit227] using c1136
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit279, unit177, unit227] using c1188
  simpa [unit229, unit228, unit230] using c1233
