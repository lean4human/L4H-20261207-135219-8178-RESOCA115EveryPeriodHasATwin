import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_2808 (z : ℕ → Bool)
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1794 : (z 240 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c2786 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c2807 : (z 238 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 286 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1724 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2140 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 246 = true))
    : (z 286 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 190 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit291 : (z 291 = true) := by
    simpa [neg11, neg3, neg7] using c1743
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg3, neg6] using c1692
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg4, unit290, unit291] using c1794
  have unit294 : (z 294 = true) := by
    simpa [neg11, unit292, neg8] using c1893
  have unit285 : (z 285 = true) := by
    simpa [neg5, neg2, neg6, neg3, neg7, neg4] using c2786
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, unit291] using c1842
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg4, neg7] using c1784
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, unit285] using c1542
  have unit234 : (z 234 = true) := by
    simpa [neg0, unit285, neg5] using c1495
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg10, unit287, neg3] using c1643
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, neg1] using c1490
  have unit238 : (z 238 = true) := by
    simpa [unit235, unit237, unit234, neg0, neg3, neg4, neg5, neg6, neg7, neg11] using c2807
  have unit188 : (z 188 = true) := by
    simpa [neg4, neg7, unit238] using c1737
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, neg7] using c1686
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, unit188] using c1681
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg4, unit188, neg2] using c1780
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg2] using c1776
  have unit184 : (z 184 = true) := by
    simpa [unit236, unit235, unit234] using c1537
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit186] using c1576
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit236, unit184, unit186] using c1580
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit237, unit185, unit187] using c1630
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1617
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit188, unit136] using c1724
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1767
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit241, unit139, unit189] using c1830
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, neg2] using c1823
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit191, unit241, neg8] using c1886
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg2] using c1876
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1868
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, neg8] using c1934
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit243, unit293, unit294] using c1944
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1917
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c1992
  have unit194 : (z 194 = true) := by
    simpa [unit244, unit192, unit142] using c1977
  have unit297 : (z 297 = true) := by
    simpa [neg11, unit295, unit245] using c2043
  have unit246 : (z 246 = true) := by
    simpa [unit296, unit244, unit194] using c2035
  have unit298 : (z 298 = true) := by
    simpa [neg10, unit296, unit246] using c2093
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit297, unit245] using c2090
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg11, unit298, neg9] using c2196
  simpa [unit248, unit247, unit298, unit246] using c2140

theorem derive51_2809 (z : ℕ → Bool)
    (c2808 : (z 286 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 190 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    : ¬ (z 233 = true) ∨ ¬ (z 190 = true) ∨ (z 308 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit286 : (z 286 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg2] using c2808
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg10, neg5, unit286] using c1496
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg2, unit286, neg6] using c1596
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, neg0] using c1484
  simpa [unit235, unit234, unit236] using c1533

theorem derive51_2810 (z : ℕ → Bool)
    (c2804 : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true))
    (c1397 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2806 : ¬ (z 289 = true) ∨ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2805 : (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2786 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true))
    (c2768 : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true))
    (c2809 : ¬ (z 233 = true) ∨ ¬ (z 190 = true) ∨ (z 308 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true))
    : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit284 : (z 284 = true) := by
    simpa [neg1, neg3, neg8] using c2804
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg3, neg8, unit284] using c1397
  have unit281 : (z 281 = true) := by
    simpa [neg3, unit283] using c1341
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0, unit283, neg1, neg2, neg7, neg8] using c2806
  have unit190 : (z 190 = true) := by
    simpa [unit289, neg0, unit283, unit284, neg1, neg2, neg6, neg7] using c2805
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit190, neg1, unit289, neg2, neg0] using c2786
  have unit233 : (z 233 = true) := by
    simpa [neg3, unit281, unit285] using c2768
  simpa [unit233, unit190, neg7, unit289, neg0, unit284, neg1, neg2, neg4, neg5, neg6] using c2809

theorem derive51_2811 (z : ℕ → Bool)
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    : ¬ (z 286 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg4, neg2, neg0] using c1496
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg5, neg0, neg3] using c1596
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, neg1] using c1484
  simpa [unit235, unit234, unit236] using c1533

theorem derive51_2812 (z : ℕ → Bool)
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2044 : (z 245 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg0, neg1] using c1876
  have unit193 : (z 193 = true) := by
    simpa [unit192, neg0] using c1925
  have unit244 : (z 244 = true) := by
    simpa [unit192, neg4, neg5] using c1937
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg3, unit193, neg4] using c1988
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit244] using c1981
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit245, neg3, neg2] using c2044
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c2034
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c2026
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, neg2] using c2092
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c2083
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c2075
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c2141
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit247] using c2131
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c2176
  have unit249 : (z 249 = true) := by
    simpa [neg7, neg6, unit299] using c2245
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c2225
  simpa [neg7, unit199, unit249, neg8] using c2288

theorem derive51_2813 (z : ℕ → Bool)
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2812 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ (z 290 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit241 : (z 241 = true) := by
    simpa [neg9, neg11] using c1834
  have unit191 : (z 191 = true) := by
    simpa [neg0, neg5, neg6, neg7, neg11, neg12, neg13, neg14] using c2812
  have unit189 : (z 189 = true) := by
    simpa [neg0, unit241, unit191] using c1831
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg9, neg0] using c1781
  have unit187 : (z 187 = true) := by
    simpa [unit188, neg10, unit189] using c1731
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg8, unit188, neg9] using c1738
  have unit236 : (z 236 = true) := by
    simpa [neg2, unit238] using c1633
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg3, neg4, unit236, neg2] using c2770
  have unit185 : (z 185 = true) := by
    simpa [neg2, unit236, neg1] using c1587
  simpa [unit186, unit185, unit187] using c1626

theorem derive51_2814 (z : ℕ → Bool)
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    : ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 237 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg1, neg0, neg3] using c1782
  have unit238 : (z 238 = true) := by
    simpa [unit188, neg4, neg3] using c1736
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, neg0] using c1726
  simpa [unit187, neg2, unit238, neg4] using c1686

theorem derive51_2815 (z : ℕ → Bool)
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c2811 : ¬ (z 286 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c2813 : ¬ (z 190 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ (z 290 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2814 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 237 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    : ¬ (z 233 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ (z 289 = true) ∨ ¬ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg3, neg7] using c1692
  have unit292 : (z 292 = true) := by
    simpa [neg14, unit290, neg4] using c1793
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg15, neg9, unit292] using c1896
  have unit296 : (z 296 = true) := by
    simpa [neg1, unit294] using c1991
  have unit300 : (z 300 = true) := by
    simpa [neg10, neg11] using c2291
  have unit285 : (z 285 = true) := by
    simpa [neg15, neg5, neg0] using c1443
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg6, neg7, neg14, neg15] using c2811
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit285] using c1542
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit285, neg6] using c1495
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg14, unit287, neg3] using c1643
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, neg0] using c1490
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit235, unit237, unit234, unit286, unit296, neg1, neg2, unit290, neg4, neg8, neg9, unit300, neg10, neg12] using c2813
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit237, neg4, neg8] using c2814
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c1825
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, neg9] using c1881
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1926
  have unit244 : (z 244 = true) := by
    simpa [unit192, neg2, neg9] using c1937
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1975
  have unit245 : (z 245 = true) := by
    simpa [unit193, unit244, neg2] using c1987
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit245] using c2031
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit296, unit244] using c2040
  have unit297 : (z 297 = true) := by
    simpa [neg15, neg1, unit245] using c2043
  have unit247 : (z 247 = true) := by
    simpa [unit195, unit246, unit245] using c2087
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c2076
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg14, unit246, unit296] using c2096
  have unit248 : (z 248 = true) := by
    simpa [unit196, unit247, unit246] using c2137
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c2125
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c2142
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit248] using c2181
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg14, unit299, neg10] using c2243
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c2226
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c2234
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c2275
  simpa [neg11, unit250, neg13, unit200] using c2335

theorem derive51_2816 (z : ℕ → Bool)
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2810 : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2804 : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true))
    (c1397 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1848 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 291 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2815 : ¬ (z 233 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true) ∨ (z 289 = true) ∨ ¬ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2768 : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1594 : (z 236 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1640 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2044 : (z 245 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit300 : (z 300 = true) := by
    simpa [neg5, neg6] using c2291
  have unit240 : (z 240 = true) := by
    simpa [neg1, neg2, neg3, neg4, unit300, neg9, neg10, neg11] using c2810
  have unit241 : (z 241 = true) := by
    simpa [unit240, neg4] using c1834
  have unit284 : (z 284 = true) := by
    simpa [neg1, neg3, neg11] using c2804
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg3, neg11, unit284] using c1397
  have unit281 : (z 281 = true) := by
    simpa [neg3, unit283] using c1341
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, neg1] using c1692
  have unit291 : (z 291 = true) := by
    simpa [neg10, neg0, neg2] using c1743
  have unit292 : (z 292 = true) := by
    simpa [neg9, unit290, unit240] using c1793
  have unit293 : (z 293 = true) := by
    simpa [unit292, neg11, unit291] using c1848
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg10, neg4, unit292] using c1896
  have unit243 : (z 243 = true) := by
    simpa [neg4, unit293, unit241] using c1890
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c1942
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c1991
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit295, unit243, neg0, unit240, unit283, unit284, neg1, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10] using c2815
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg3, unit233, unit281] using c2768
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit285, unit284] using c1492
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit285] using c1541
  have unit236 : (z 236 = true) := by
    simpa [unit286, unit287, neg1] using c1594
  have unit237 : (z 237 = true) := by
    simpa [neg0, neg1, unit287] using c1645
  have unit238 : (z 238 = true) := by
    simpa [unit237, neg1, unit236] using c1640
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit237, neg2] using c1688
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit290, unit238, unit240] using c1738
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit187] using c1725
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit240] using c1781
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c1826
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c1875
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit294, unit192, neg4] using c1938
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit243] using c1931
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c1984
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1976
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c2025
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit245, unit295, unit296] using c2044
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c2033
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit246] using c2081
  have unit247 : (z 247 = true) := by
    simpa [unit297, unit245, unit195] using c2085
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c2092
  have unit248 : (z 248 = true) := by
    simpa [unit196, unit247, unit246] using c2137
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c2126
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c2141
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit299, unit247] using c2190
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c2175
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg5, unit249, neg7] using c2288
  have unit250 : (z 250 = true) := by
    simpa [unit249, neg7] using c2284
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c2276
  simpa [unit200, neg8, neg7, unit250] using c2337

theorem derive51_2817 (z : ℕ → Bool)
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2804 : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true))
    (c1397 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2810 : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2816 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1698 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 288 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1689 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 239 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1639 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 238 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c2768 : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit300 : (z 300 = true) := by
    simpa [neg4, neg5] using c2291
  have unit284 : (z 284 = true) := by
    simpa [neg0, neg2, neg10] using c2804
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg2, neg10, unit284] using c1397
  have unit281 : (z 281 = true) := by
    simpa [neg2, unit283] using c1341
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg1, neg2, neg3, unit300, neg8, neg9, neg10] using c2810
  have unit241 : (z 241 = true) := by
    simpa [unit240, neg3] using c1834
  have unit289 : (z 289 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10] using c2816
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg9, neg1, unit289] using c1746
  have unit290 : (z 290 = true) := by
    simpa [unit289, neg10, neg0] using c1698
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit291, neg1, unit241] using c1788
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg8, unit240, unit290] using c1796
  have unit238 : (z 238 = true) := by
    simpa [neg1, unit290, unit240] using c1739
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit292, unit240, neg3] using c1838
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit289, neg1] using c1689
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit236 : (z 236 = true) := by
    simpa [unit237, neg0, unit238] using c1639
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg8, unit237, unit289] using c1646
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, neg1] using c1732
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg9, unit236, neg0] using c1596
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit285, unit284] using c1495
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit233 : (z 233 = true) := by
    simpa [neg2, unit281, unit285] using c2768
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, unit233] using c1490
  simpa [unit287, unit185, unit235, unit237] using c1588

theorem derive51_2818 (z : ℕ → Bool)
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    : ¬ (z 238 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 187 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit237 : (z 237 = true) := by
    simpa [neg3, neg0, neg4] using c1686
  simpa [neg2, neg1, unit237, neg0] using c1636

theorem derive51_2819 (z : ℕ → Bool)
    (c2818 : ¬ (z 238 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 187 = true) ∨ ¬ (z 239 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c2818
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, neg2] using c1684
  simpa [unit237, neg0, unit238] using c1633

theorem derive51_2822 (z : ℕ → Bool)
    (c1547 : (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 287 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    : ¬ (z 287 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 282 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit285 : (z 285 = true) := by
    simpa [neg2, neg7, neg0] using c1547
  have unit235 : (z 235 = true) := by
    simpa [neg3, neg0, neg1] using c1589
  have unit234 : (z 234 = true) := by
    simpa [unit235, neg2, neg3] using c1539
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit285, unit235] using c1489
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg5, unit234, neg2] using c1496
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg6, unit233, unit285] using c1446
  simpa [unit283, neg4, unit284] using c1391

theorem derive51_2823 (z : ℕ → Bool)
    (c1697 : (z 288 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 290 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1847 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 293 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1997 : (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    : ¬ (z 289 = true) ∨ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg1, neg0, neg6] using c1697
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg5, neg2, neg0] using c1746
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c1791
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit291, unit292, neg6] using c1847
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg5, neg3, unit292] using c1896
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c1941
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit294, unit295, neg6] using c1997
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c2042
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c2091
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit297, unit298, neg6] using c2147
  simpa [unit299, unit298, neg4] using c2192

theorem derive51_2824 (z : ℕ → Bool)
    (c1998 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 294 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1990 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2194 : (z 248 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c2088 : (z 297 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 295 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 241 = true) ∨ (z 190 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit296 : (z 296 = true) := by
    simpa [neg0, neg10, neg2] using c1998
  have unit243 : (z 243 = true) := by
    simpa [neg1, neg2, neg0] using c1944
  have unit244 : (z 244 = true) := by
    simpa [unit243, neg2, neg5] using c1940
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg1, neg3, unit243] using c1888
  have unit245 : (z 245 = true) := by
    simpa [unit244, neg0, unit243] using c1990
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg4] using c1875
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit296, unit244] using c2040
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg9, unit245, neg0] using c2046
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit243] using c1931
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg8, unit246, unit296] using c2096
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1976
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c2025
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit298, unit299, neg6] using c2194
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit297, unit195, unit245] using c2088
  have unit249 : (z 249 = true) := by
    simpa [neg7, neg6, unit299] using c2245
  simpa [unit247, unit248, unit299, unit249] using c2189

theorem derive51_2825 (z : ℕ → Bool)
    (c2823 : ¬ (z 289 = true) ∨ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1740 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c2824 : ¬ (z 295 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 241 = true) ∨ (z 190 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c2819 : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c2822 : ¬ (z 287 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 282 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    : ¬ (z 237 = true) ∨ (z 190 = true) ∨ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2, neg3, neg5, neg6, neg9, neg10] using c2823
  have unit287 : (z 287 = true) := by
    simpa [neg2, unit289] using c1641
  have unit291 : (z 291 = true) := by
    simpa [neg9, unit289, neg3] using c1743
  have unit290 : (z 290 = true) := by
    simpa [unit289, neg2] using c1691
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, neg0, neg3] using c1688
  have unit238 : (z 238 = true) := by
    simpa [neg0, neg3] using c1684
  have unit240 : (z 240 = true) := by
    simpa [neg3, unit290, unit238] using c1740
  have unit241 : (z 241 = true) := by
    simpa [unit240, neg5] using c1834
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg8, unit240, unit290] using c1796
  have unit294 : (z 294 = true) := by
    simpa [neg9, unit292, neg5] using c1893
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, unit291] using c1842
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit293, unit294, unit241, neg1, neg5, neg6, neg7, neg8, neg9, neg10] using c2824
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg8, unit293, unit295] using c1943
  have unit191 : (z 191 = true) := by
    simpa [unit243, neg5, unit241] using c1887
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg1, unit191] using c1826
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg1] using c1775
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit236 : (z 236 = true) := by
    simpa [unit186, neg3, unit187] using c2819
  have unit286 : (z 286 = true) := by
    simpa [neg9, neg2, unit236] using c1593
  simpa [unit287, neg0, unit286, unit236, neg4, neg8, neg9, neg10] using c2822

theorem derive51_2826 (z : ℕ → Bool)
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c2814 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 237 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 240 = true) ∨ (z 237 = true) ∨ (z 190 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit238 : (z 238 = true) := by
    simpa [neg4, neg3, neg0] using c1739
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg2, neg1, neg0, neg4] using c2814
  have unit187 : (z 187 = true) := by
    simpa [neg1, unit238, neg4] using c1686
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg2] using c1775
  simpa [unit189, unit188, neg4, unit187] using c1732

theorem derive51_2827 (z : ℕ → Bool)
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1848 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 291 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    : (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg0, neg3] using c1784
  have unit292 : (z 292 = true) := by
    simpa [neg0, neg1, neg2] using c1795
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg6, neg4, unit292] using c1896
  have unit293 : (z 293 = true) := by
    simpa [unit292, neg7, neg1] using c1848
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, neg4, unit293] using c1889
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c1942
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, neg4] using c1934
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit296] using c2039
  have unit297 : (z 297 = true) := by
    simpa [neg6, unit295, unit245] using c2043
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c2084
  have unit298 : (z 298 = true) := by
    simpa [unit246, unit297, unit296] using c2095
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c2133
  simpa [neg6, unit248, unit298, neg5] using c2196

theorem derive51_2828 (z : ℕ → Bool)
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2817 : ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2823 : ¬ (z 289 = true) ∨ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c2827 : (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2825 : ¬ (z 237 = true) ∨ (z 190 = true) ∨ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2826 : ¬ (z 240 = true) ∨ (z 237 = true) ∨ (z 190 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 239 = true))
    : ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c2291
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9] using c2817
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit288, neg0, neg2, unit300, neg8, neg9] using c2823
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit288] using c1691
  have unit291 : (z 291 = true) := by
    simpa [neg8, unit289, neg0] using c1743
  have unit240 : (z 240 = true) := by
    simpa [unit291, unit290, neg0, neg2, unit300, neg8, neg9] using c2827
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg7, unit240, unit290] using c1796
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit292, unit240, neg2] using c1838
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit190, unit288, neg0, neg1, neg2, unit300, neg3, neg7, neg8, neg9] using c2825
  simpa [unit240, unit237, unit190, unit290, neg0] using c2826

theorem derive51_2829 (z : ℕ → Bool)
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2140 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 298 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 297 = true) ∨ (z 296 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg5, neg0, neg4] using c2196
  have unit246 : (z 246 = true) := by
    simpa [neg3, neg2, neg0] using c2094
  have unit247 : (z 247 = true) := by
    simpa [unit246, neg2, neg1] using c2090
  simpa [unit248, unit247, neg0, unit246] using c2140

theorem derive51_2830 (z : ℕ → Bool)
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1778 : (z 138 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    : (z 188 = true) ∨ (z 197 = true) ∨ (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit186 : (z 186 = true) := by
    simpa [neg10, neg0] using c1675
  have unit138 : (z 138 = true) := by
    simpa [neg0, neg4, neg11] using c1778
  have unit185 : (z 185 = true) := by
    simpa [neg8, unit186] using c1576
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg9, neg8, unit186] using c1580
  have unit135 : (z 135 = true) := by
    simpa [neg10, unit186, unit185] using c1629
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit186] using c1623
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1668
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, neg4] using c1773
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1818
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1867
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg7, unit141, neg6] using c1930
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, neg5] using c1923
  have unit195 : (z 195 = true) := by
    simpa [neg2, unit193] using c2025
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1968
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c2017
  have unit196 : (z 196 = true) := by
    simpa [neg3, neg2, unit144] using c2077
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit195] using c2073
  simpa [unit145, neg1, unit196, unit195] using c2129

theorem derive51_2831 (z : ℕ → Bool)
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c2829 : ¬ (z 298 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 297 = true) ∨ (z 296 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2830 : (z 188 = true) ∨ (z 197 = true) ∨ (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 190 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1728 : (z 137 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    : (z 295 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg5, neg6, neg7] using c1839
  have unit294 : (z 294 = true) := by
    simpa [neg11, unit292, neg7] using c1893
  have unit190 : (z 190 = true) := by
    simpa [neg5, neg6, neg7] using c1836
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg0, unit294] using c1992
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg10, neg4, neg0] using c1943
  have unit297 : (z 297 = true) := by
    simpa [unit296, neg0] using c2041
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, neg7] using c1934
  have unit191 : (z 191 = true) := by
    simpa [unit243, neg7, neg6] using c1887
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg7, unit190] using c1882
  have unit189 : (z 189 = true) := by
    simpa [unit190, neg6, unit191] using c1831
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit245, unit297, unit296, neg8, neg11] using c2829
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c2142
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg10, unit296, unit298] using c2093
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg10, unit299, neg9] using c2243
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c2084
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit299, unit247, unit249] using c2185
  have unit188 : (z 188 = true) := by
    simpa [unit197, unit194, unit246, unit189, unit192, unit191, unit243, neg1, neg2, neg3, unit190] using c2830
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg5, unit188, unit190] using c1780
  have unit137 : (z 137 = true) := by
    simpa [neg3, unit188, unit189] using c1728
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1768
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1817
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit191] using c1873
  have unit193 : (z 193 = true) := by
    simpa [unit141, unit192, unit191] using c1929
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1918
  simpa [unit142, unit194, unit193, unit192] using c1979

theorem derive51_2832 (z : ℕ → Bool)
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1685 : (z 289 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c2831 : (z 295 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : (z 237 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit241 : (z 241 = true) := by
    simpa [neg6, neg7] using c2762
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg5, unit241, neg7] using c1839
  have unit294 : (z 294 = true) := by
    simpa [neg11, unit292, neg7] using c1893
  have unit238 : (z 238 = true) := by
    simpa [neg6, neg5] using c1733
  have unit190 : (z 190 = true) := by
    simpa [neg5, unit241, neg7] using c1836
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg3, neg0, neg6] using c1685
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, neg3, neg2] using c1645
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, unit238] using c1634
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, neg2] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit235 : (z 235 = true) := by
    simpa [unit236, neg0] using c1583
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit285, neg1] using c1495
  have unit184 : (z 184 = true) := by
    simpa [unit236, unit235, unit234] using c1537
  have unit295 : (z 295 = true) := by
    simpa [unit184, unit236, unit187, neg4, neg5, unit241, neg7, neg8, neg9, neg10, neg11] using c2831
  have unit243 : (z 243 = true) := by
    simpa [neg4, unit294, unit295] using c1944
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg4, unit241, unit243] using c1888
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit189] using c1725
  simpa [unit189, unit188, unit190] using c1776

theorem derive51_2833 (z : ℕ → Bool)
    (c1998 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 294 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1990 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2194 : (z 248 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    : ¬ (z 295 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit296 : (z 296 = true) := by
    simpa [neg0, neg9, neg2] using c1998
  have unit243 : (z 243 = true) := by
    simpa [neg1, neg2, neg0] using c1944
  have unit244 : (z 244 = true) := by
    simpa [unit243, neg2, neg5] using c1940
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg1, neg4, unit243] using c1888
  have unit245 : (z 245 = true) := by
    simpa [unit244, neg0, unit243] using c1990
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg3] using c1876
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit296, unit244] using c2040
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg8, unit245, neg0] using c2046
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1925
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg7, unit246, unit296] using c2096
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit244] using c1981
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c2026
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit298, unit299, neg6] using c2194
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c2075
  simpa [unit298, unit196, unit246, unit248] using c2138

theorem derive51_2834 (z : ℕ → Bool)
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2804 : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true))
    (c2832 : (z 237 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c2833 : ¬ (z 295 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c2829 : ¬ (z 298 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 297 = true) ∨ (z 296 = true) ∨ ¬ (z 300 = true) ∨ (z 308 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    : ¬ (z 291 = true) ∨ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit241 : (z 241 = true) := by
    simpa [neg1, neg3] using c2762
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg1, neg0, unit241] using c1789
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit240, unit241, neg3] using c1839
  have unit190 : (z 190 = true) := by
    simpa [unit240, unit241, neg3] using c1836
  have unit238 : (z 238 = true) := by
    simpa [neg1, unit240] using c1733
  have unit294 : (z 294 = true) := by
    simpa [neg7, unit292, neg3] using c1893
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg0] using c1842
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, neg0] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg0] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit284 : (z 284 = true) := by
    simpa [unit288, neg2, neg8] using c2804
  have unit237 : (z 237 = true) := by
    simpa [unit284, unit288, unit289, unit293, unit240, neg1, neg3, neg4, neg5, neg6, neg7] using c2832
  have unit187 : (z 187 = true) := by
    simpa [neg1, unit238, unit237] using c1687
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit293, unit294, unit190, unit241, neg3, neg4, neg6, neg7, neg8] using c2833
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c1992
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg6, unit293, unit295] using c1943
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c2041
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, neg3] using c1934
  have unit191 : (z 191 = true) := by
    simpa [unit243, neg3, unit241] using c1887
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg3, unit190] using c1882
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit245, unit297, unit296, neg4, neg7] using c2829
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg1, unit187, unit189] using c1730
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit189] using c1726
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c2142
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg6, unit296, unit298] using c2093
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit240, unit188, unit190] using c1780
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg6, unit299, neg5] using c2243
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c2084
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1767
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit299, unit247, unit249] using c2185
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit190] using c1823
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1868
  have unit193 : (z 193 = true) := by
    simpa [unit141, unit192, unit191] using c1929
  have unit145 : (z 145 = true) := by
    simpa [unit191, unit193, unit194, unit243] using c2763
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c2026
  simpa [unit247, unit195, unit197, unit145] using c2127

theorem derive51_2835 (z : ℕ → Bool)
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    : (z 293 = true) ∨ (z 295 = true) ∨ (z 291 = true) ∨ ¬ (z 242 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit294 : (z 294 = true) := by
    simpa [neg0, neg1] using c1941
  have unit292 : (z 292 = true) := by
    simpa [neg2, neg0] using c1841
  simpa [neg4, neg3, unit292, unit294] using c1896

theorem derive51_2836 (z : ℕ → Bool)
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    : ¬ (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 202 = true) ∨ (z 203 = true) ∨ ¬ (z 153 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit201 : (z 201 = true) := by
    simpa [neg0, neg2] using c2376
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg1, neg0, neg2] using c2380
  have unit151 : (z 151 = true) := by
    simpa [neg3, neg2, unit201] using c2429
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit150, unit151, neg2] using c2423
  simpa [unit152, unit151, neg4] using c2468

theorem derive51_2837 (z : ℕ → Bool)
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2030 : (z 245 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit297 : (z 297 = true) := by
    simpa [neg3, neg5] using c2041
  have unit192 : (z 192 = true) := by
    simpa [neg0, neg6, neg1] using c1882
  have unit193 : (z 193 = true) := by
    simpa [unit192, neg4, neg0] using c1932
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg5, unit193, neg4] using c1988
  have unit194 : (z 194 = true) := by
    simpa [unit193, neg2, unit192] using c1982
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, neg2] using c2034
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c2083
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit246, neg3, unit297] using c2094
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c2142
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg12, unit299, neg9] using c2243
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg7] using c2233
  have unit196 : (z 196 = true) := by
    simpa [unit246, unit247, unit248] using c2136
  have unit197 : (z 197 = true) := by
    simpa [unit249, unit248, unit247] using c2187
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit196] using c2076
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit246, unit194, unit196] using c2080
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit248, unit196] using c2182
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit245, unit193, unit195] using c2030
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c2067
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit196] using c2123
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit146, unit145] using c2168
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit146] using c2217
  have unit199 : (z 199 = true) := by
    simpa [unit147, unit198, unit197] using c2229
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit147, unit148, unit199] using c2273
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg8, unit199] using c2326
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit197, unit249, unit199, neg8] using c2796
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg10, unit201, neg11] using c2427
  simpa [unit150, unit149, unit151] using c2367

theorem derive51_2838 (z : ℕ → Bool)
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2837 : ¬ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 309 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    : ¬ (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 242 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit248 : (z 248 = true) := by
    simpa [neg7, neg8] using c2233
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5, neg6, neg8, neg9, neg10, neg11, neg12, neg13] using c2837
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg0] using c1876
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1925
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg5, unit193, neg4] using c1988
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, neg2] using c1981
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c2026
  have unit247 : (z 247 = true) := by
    simpa [neg1, unit245] using c2083
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c2075
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit247] using c2131
  simpa [unit197, neg7, unit248, unit247] using c2187

theorem derive51_2840 (z : ℕ → Bool)
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    : ¬ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg4, neg0, neg1] using c2046
  have unit296 : (z 296 = true) := by
    simpa [neg0, neg1] using c2042
  have unit246 : (z 246 = true) := by
    simpa [neg2, neg1, unit296] using c2095
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit245, unit246, neg1] using c2089
  simpa [unit247, unit246, neg3] using c2134

theorem derive51_2841 (z : ℕ → Bool)
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2044 : (z 245 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    : ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ (z 200 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit246 : (z 246 = true) := by
    simpa [neg3, neg2, neg0] using c2095
  have unit245 : (z 245 = true) := by
    simpa [neg1, neg0, neg2] using c2044
  have unit247 : (z 247 = true) := by
    simpa [unit246, neg2, unit245] using c2090
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg3, unit246, neg4] using c2138
  have unit197 : (z 197 = true) := by
    simpa [neg5, neg4, unit247] using c2187
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, neg4] using c2181
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c2226
  simpa [unit199, unit198, neg6] using c2275

theorem derive51_2842 (z : ℕ → Bool)
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    : ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit193 : (z 193 = true) := by
    simpa [neg0, neg2, neg1] using c2031
  have unit244 : (z 244 = true) := by
    simpa [neg5, neg4, neg0] using c2035
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg6, unit193, neg2] using c1988
  simpa [unit243, neg3, unit244] using c1934

theorem derive51_2843 (z : ℕ → Bool)
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c2119 : (z 196 = true) ∨ (z 144 = true) ∨ (z 146 = true) ∨ ¬ (z 94 = true))
    : (z 199 = true) ∨ (z 144 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit202 : (z 202 = true) := by
    simpa [neg6, neg7] using c2475
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg4, neg3, neg0] using c2227
  have unit201 : (z 201 = true) := by
    simpa [neg5, neg0] using c2325
  have unit151 : (z 151 = true) := by
    simpa [neg6, unit202, unit201] using c2429
  have unit150 : (z 150 = true) := by
    simpa [neg5, unit201, unit202] using c2378
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg6, unit151, neg8] using c2472
  have unit152 : (z 152 = true) := by
    simpa [unit151, neg8] using c2468
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit201, unit151] using c2373
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg7, unit152, neg9] using c2522
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit151] using c2416
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2360
  have unit97 : (z 97 = true) := by
    simpa [unit99, unit100] using c2629
  have unit148 : (z 148 = true) := by
    simpa [unit98, unit149, unit150] using c2320
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  simpa [neg2, neg1, unit146, unit94] using c2119

theorem derive51_2844 (z : ℕ → Bool)
    (c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2170 : (z 95 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true))
    (c2120 : (z 94 = true) ∨ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true))
    : ¬ (z 150 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 144 = true) ∨ (z 200 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg7, neg5, neg0] using c2322
  have unit99 : (z 99 = true) := by
    simpa [neg3, neg0, neg2] using c2371
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c2259
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, neg4] using c2216
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit145 : (z 145 = true) := by
    simpa [unit95, neg1, neg4] using c2170
  simpa [unit94, neg6, unit145, neg1] using c2120

theorem derive51_2845 (z : ℕ → Bool)
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2842 : ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2843 : (z 199 = true) ∨ (z 144 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2844 : ¬ (z 150 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 144 = true) ∨ (z 200 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    : (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit195 : (z 195 = true) := by
    simpa [neg0, neg1] using c2125
  have unit198 : (z 198 = true) := by
    simpa [neg1, neg0] using c2175
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, neg2, neg3, neg4, neg5, neg6] using c2842
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg4, unit194, neg0] using c2077
  have unit199 : (z 199 = true) := by
    simpa [unit144, neg0, neg1, neg7, neg8, neg11, neg12, neg13, neg14] using c2843
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg8, unit199] using c2326
  have unit148 : (z 148 = true) := by
    simpa [neg8, unit199, unit198] using c2279
  have unit147 : (z 147 = true) := by
    simpa [neg1, unit198, unit199] using c2228
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg10, unit201, neg11] using c2427
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit199, unit147] using c2274
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit198, unit148] using c2223
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit146, unit149, unit151, unit147, unit148, unit144, neg8] using c2844
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit150] using c2417
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg12, unit152, neg14] using c2522
  have unit101 : (z 101 = true) := by
    simpa [unit151, unit152, neg13] using c2470
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, neg15] using c63
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, neg16] using c215
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit57, unit56] using c260
  simpa [unit58, unit57, neg9] using c309

theorem derive51_2846 (z : ℕ → Bool)
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2319 : (z 200 = true) ∨ (z 148 = true) ∨ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    : (z 150 = true) ∨ (z 151 = true) ∨ (z 148 = true) ∨ (z 200 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit152 : (z 152 = true) := by
    simpa [neg1, neg0] using c2417
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg3, neg2, neg0] using c2319
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg4, unit152, neg6] using c2522
  have unit101 : (z 101 = true) := by
    simpa [neg1, unit152, neg5] using c2470
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit152] using c2466
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2410
  simpa [unit99, unit98, unit100] using c2359

theorem derive51_2847 (z : ℕ → Bool)
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 52 = true) ∨ ¬ (z 102 = true) ∨ (z 59 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit53 : (z 53 = true) := by
    simpa [neg0, neg3, neg1] using c12
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg4, neg0] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg5, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg6, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg7, unit55] using c216
  have unit58 : (z 58 = true) := by
    simpa [unit57, neg8, unit56] using c266
  simpa [neg2, unit58, neg9, unit57] using c316

theorem derive51_2848 (z : ℕ → Bool)
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2845 : (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2846 : (z 150 = true) ∨ (z 151 = true) ∨ (z 148 = true) ∨ (z 200 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2847 : ¬ (z 52 = true) ∨ ¬ (z 102 = true) ∨ (z 59 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    : ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg2, neg0] using c2084
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg5, unit247, neg6] using c2185
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg0, neg1, neg2, neg3, neg4, neg6, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg18] using c2845
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c2176
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c2225
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg7, unit198, neg8] using c2277
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg8, unit199] using c2326
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg10, unit201, neg11] using c2427
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit148, neg8, neg12, neg13, neg14] using c2846
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit102 : (z 102 = true) := by
    simpa [unit152, neg13, neg14] using c2520
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, neg9, neg14, neg15, neg16, neg17, neg18, neg19, neg20] using c2847
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit52, unit102, neg13] using c2516
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2460
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2409
  have unit149 : (z 149 = true) := by
    simpa [unit201, unit151, unit99] using c2369
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  simpa [unit98, unit148, unit149, unit150] using c2320

theorem derive51_2849 (z : ℕ → Bool)
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2848 : ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2838 : ¬ (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 242 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 309 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    : ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit248 : (z 248 = true) := by
    simpa [neg5, neg6] using c2233
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20] using c2848
  have unit244 : (z 244 = true) := by
    simpa [unit245, neg1] using c2033
  have unit247 : (z 247 = true) := by
    simpa [neg1, unit245] using c2083
  have unit243 : (z 243 = true) := by
    simpa [neg0, unit244] using c1934
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit244, unit243] using c1987
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg1, unit244, neg2, unit243, neg3, neg0, neg5, neg6, neg7, neg9, neg10, neg11, neg21] using c2838
  have unit196 : (z 196 = true) := by
    simpa [neg1, unit247, unit248] using c2136
  have unit197 : (z 197 = true) := by
    simpa [neg5, unit248, unit247] using c2187
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit195] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  simpa [unit190, unit191, neg0, unit192] using c1881

theorem derive51_2851 (z : ℕ → Bool)
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    : (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 200 = true) ∨ ¬ (z 202 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, neg3, neg1] using c2279
  have unit147 : (z 147 = true) := by
    simpa [unit199, neg1, neg2] using c2229
  have unit201 : (z 201 = true) := by
    simpa [neg3, unit199] using c2325
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg0, unit147] using c2268
  have unit151 : (z 151 = true) := by
    simpa [neg5, neg4, unit201] using c2429
  have unit150 : (z 150 = true) := by
    simpa [neg3, unit201, neg4] using c2378
  simpa [unit149, unit150, unit201, unit151] using c2373

theorem derive51_2852 (z : ℕ → Bool)
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2272 : (z 199 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit202 : (z 202 = true) := by
    simpa [neg4, neg5] using c2475
  have unit147 : (z 147 = true) := by
    simpa [neg0, neg1, neg2] using c2229
  have unit201 : (z 201 = true) := by
    simpa [neg3, neg0] using c2325
  have unit151 : (z 151 = true) := by
    simpa [neg4, unit202, unit201] using c2429
  have unit150 : (z 150 = true) := by
    simpa [neg3, unit201, unit202] using c2378
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg4, unit151, neg6] using c2472
  have unit152 : (z 152 = true) := by
    simpa [unit151, neg6] using c2468
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit201, unit151] using c2373
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg5, unit152, neg7] using c2522
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg0, unit147, unit149] using c2272
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit99 : (z 99 = true) := by
    simpa [unit97, unit100] using c2629
  simpa [unit101, unit100, unit151, unit99] using c2416

theorem derive51_2853 (z : ℕ → Bool)
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2851 : (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 200 = true) ∨ ¬ (z 202 = true) ∨ (z 203 = true))
    (c2852 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    : ¬ (z 197 = true) ∨ (z 246 = true) ∨ (z 299 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit202 : (z 202 = true) := by
    simpa [neg7, neg8] using c2475
  have unit247 : (z 247 = true) := by
    simpa [neg2, neg4, neg0] using c2185
  have unit196 : (z 196 = true) := by
    simpa [neg1, unit247, neg3] using c2136
  have unit198 : (z 198 = true) := by
    simpa [neg0, neg3, unit196] using c2182
  have unit148 : (z 148 = true) := by
    simpa [unit198, neg0, neg5, unit202, neg7] using c2851
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg0, neg5, neg7, neg8, neg9, neg10] using c2852
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg5, unit199] using c2326
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg4, neg0, unit199] using c2230
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg0, neg4, unit199, neg5] using c2796
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg6, unit201, neg7] using c2427
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit147, unit148, unit199] using c2273
  simpa [unit150, unit149, unit151] using c2367

theorem derive51_2854 (z : ℕ → Bool)
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2846 : (z 150 = true) ∨ (z 151 = true) ∨ (z 148 = true) ∨ (z 200 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2795 : (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 297 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 201 = true) ∨ (z 151 = true) ∨ (z 308 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2847 : ¬ (z 52 = true) ∨ ¬ (z 102 = true) ∨ (z 59 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    : (z 198 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 297 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit199 : (z 199 = true) := by
    simpa [neg0, neg1] using c2225
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg5, neg0, neg6] using c2277
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg6, unit199] using c2326
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg8, unit201, neg9] using c2427
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit148, neg6, neg10, neg11, neg12] using c2846
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg1, neg2, unit150, neg3, neg4, neg5, neg6, unit201, unit151, neg19] using c2795
  have unit102 : (z 102 = true) := by
    simpa [unit152, neg11, neg12] using c2520
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, neg7, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c2847
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit52, unit102, neg11] using c2516
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2409
  have unit149 : (z 149 = true) := by
    simpa [unit201, unit151, unit99] using c2369
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  simpa [unit98, unit148, unit149, unit150] using c2320

theorem derive51_2855 (z : ℕ → Bool)
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2844 : ¬ (z 150 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 144 = true) ∨ (z 200 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2847 : ¬ (z 52 = true) ∨ ¬ (z 102 = true) ∨ (z 59 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c422 : (z 162 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true))
    (c569 : (z 165 = true) ∨ (z 113 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c621 : (z 64 = true) ∨ (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true))
    (c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1435 : (z 284 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1469 : (z 183 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 81 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c722 : (z 168 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2804 : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c828 : (z 119 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true))
    (c869 : (z 171 = true) ∨ (z 119 = true) ∨ (z 121 = true) ∨ ¬ (z 69 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c927 : (z 223 = true) ∨ (z 171 = true) ∨ (z 173 = true) ∨ ¬ (z 121 = true))
    (c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c977 : (z 224 = true) ∨ (z 172 = true) ∨ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1180 : (z 228 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    : ¬ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 146 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 196 = true) ∨ ¬ (z 245 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 200 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 214 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32, neg33⟩
  have unit195 : (z 195 = true) := by
    simpa [neg6, neg8] using c2125
  have unit294 : (z 294 = true) := by
    simpa [neg12, neg11] using c1991
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg29, neg24] using c426
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit161, neg23, neg14] using c372
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg33] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, neg28] using c791
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg25, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit219 : (z 219 = true) := by
    simpa [neg33, neg27] using c683
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg3, neg0] using c2418
  have unit144 : (z 144 = true) := by
    simpa [neg0, neg2, neg1, neg3, neg4, neg5, neg13] using c2844
  have unit102 : (z 102 = true) := by
    simpa [unit152, neg15, neg16] using c2520
  have unit194 : (z 194 = true) := by
    simpa [neg10, neg6, unit144] using c2077
  have unit145 : (z 145 = true) := by
    simpa [unit144, neg2] using c2118
  have unit94 : ¬ (z 94 = true) := by
    simpa [neg6, unit144, neg2] using c2122
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit59, neg16, neg17, neg18, neg19, neg20, neg21, neg23] using c2847
  have unit193 : (z 193 = true) := by
    simpa [unit194, neg7, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [neg11, neg10, unit194] using c2035
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit95 : ¬ (z 95 = true) := by
    simpa [neg8, unit145, neg4] using c2172
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit52, unit102] using c6
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg12, unit193, neg7] using c1988
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit52] using c57
  have unit241 : (z 241 = true) := by
    simpa [neg9, unit243] using c1883
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, neg12, unit294] using c1945
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, neg18] using c115
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit243, unit141, unit193] using c1930
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit55, unit54] using c160
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit55] using c209
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit56, unit57, neg21] using c265
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, neg9, unit241] using c1837
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c359
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit188 : (z 188 = true) := by
    simpa [unit240, unit190, unit138] using c1777
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg29, unit60, neg22] using c422
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, neg14] using c415
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit112, neg29, neg24] using c478
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, neg14] using c468
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c460
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c509
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit186, unit84, unit136] using c1622
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit85, unit84, unit135] using c1616
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit164, neg26, neg33, neg32, neg29] using c2648
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit114] using c565
  have unit115 : (z 115 = true) := by
    simpa [neg26, unit113, unit63] using c569
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit134, unit186, unit185] using c1579
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit83, unit84] using c1560
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, neg33, unit219] using c736
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c610
  have unit116 : (z 116 = true) := by
    simpa [unit64, unit115, unit114] using c621
  have unit167 : (z 167 = true) := by
    simpa [neg27, neg26, unit115] using c627
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c1517
  have unit81 : (z 81 = true) := by
    simpa [unit82, unit83] using c1509
  have unit222 : (z 222 = true) := by
    simpa [neg25, unit220] using c833
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit220, unit274, neg25, neg28, neg33] using c2645
  have unit117 : (z 117 = true) := by
    simpa [unit65, unit116, unit115] using c671
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c659
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit284, unit234, unit182] using c1435
  have unit131 : (z 131 = true) := by
    simpa [unit183, unit133, unit81] using c1469
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit168, unit66, unit116] using c722
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit117] using c715
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit282 : (z 282 = true) := by
    simpa [unit284, unit288, neg31] using c2804
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit182, unit132] using c1423
  have unit181 : (z 181 = true) := by
    simpa [unit233, unit183, unit131] using c1427
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c760
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c809
  have unit129 : (z 129 = true) := by
    simpa [unit130, unit181, unit131] using c1373
  have unit231 : (z 231 = true) := by
    simpa [unit283, unit233, unit181] using c1385
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit232, unit182] using c1381
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit119, unit169, unit170] using c828
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit120] using c865
  have unit121 : (z 121 = true) := by
    simpa [unit171, unit119, unit69] using c869
  have unit128 : (z 128 = true) := by
    simpa [unit129, unit180, unit130] using c1323
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit282, unit232] using c1339
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit231, unit181] using c1331
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit171, neg25, unit222] using c886
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit173 : (z 173 = true) := by
    simpa [unit223, unit171, unit121] using c927
  have unit122 : (z 122 = true) := by
    simpa [unit70, unit121, unit120] using c921
  have unit127 : (z 127 = true) := by
    simpa [unit128, unit179, unit129] using c1273
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg30, unit230, unit282] using c1296
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit230, unit180] using c1281
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit174 : (z 174 = true) := by
    simpa [unit224, unit172, unit122] using c977
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit280, unit178, unit230] using c1238
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit178, unit128] using c1223
  have unit226 : (z 226 = true) := by
    simpa [unit276, unit224, unit174] using c1035
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit228, unit126, unit178] using c1180
  simpa [unit176, unit175, unit226, unit174] using c1082

theorem derive51_2856 (z : ℕ → Bool)
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2855 : ¬ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 146 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 196 = true) ∨ ¬ (z 245 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 200 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    : ¬ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 245 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 200 = true) ∨ ¬ (z 111 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 214 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31⟩
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg3, neg1] using c2176
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg27, neg22] using c426
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit161, neg21, neg9] using c372
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg8, neg0] using c2326
  have unit148 : (z 148 = true) := by
    simpa [neg8, neg0, neg1] using c2279
  have unit147 : (z 147 = true) := by
    simpa [neg3, neg1, neg0] using c2228
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg10, unit201, neg11] using c2427
  have unit146 : (z 146 = true) := by
    simpa [unit147, neg1, unit148] using c2223
  have unit149 : (z 149 = true) := by
    simpa [unit148, neg0, unit147] using c2274
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit149, unit146, unit151, unit147, unit148, unit196, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31] using c2855
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit150] using c2417
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg12, unit152, neg14] using c2522
  have unit101 : (z 101 = true) := by
    simpa [unit151, unit152, neg13] using c2470
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, neg15] using c63
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, neg18] using c215
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit57, unit56] using c260
  simpa [unit58, unit57, unit59] using c309

theorem derive51_2857 (z : ℕ → Bool)
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2802 : (z 111 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2836 : ¬ (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 202 = true) ∨ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2840 : ¬ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 308 = true))
    (c2841 : ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ (z 200 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2849 : ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) ∨ (z 309 = true))
    (c2853 : ¬ (z 197 = true) ∨ (z 246 = true) ∨ (z 299 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2854 : (z 198 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 297 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true) ∨ (z 308 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2856 : ¬ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 245 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 200 = true) ∨ ¬ (z 111 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2843 : (z 199 = true) ∨ (z 144 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true))
    (c622 : (z 166 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c769 : (z 169 = true) ∨ (z 117 = true) ∨ (z 119 = true) ∨ ¬ (z 67 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true))
    (c1669 : (z 187 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1666 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 84 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1610 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1009 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c1021 : (z 72 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c1065 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 74 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1072 : (z 175 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1110 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1522 : (z 184 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1128 : (z 125 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1159 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1219 : (z 178 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 76 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 110 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 303 = true) ∨ (z 304 = true) ∨ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 159 = true) ∨ (z 214 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg17, neg1] using c426
  have unit109 : (z 109 = true) := by
    simpa [unit161, neg11, neg20] using c329
  have unit254 : (z 254 = true) := by
    simpa [neg4, neg5] using c2533
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg22] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, neg15] using c791
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg12, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit219 : (z 219 = true) := by
    simpa [neg22, neg14] using c683
  have unit108 : (z 108 = true) := by
    simpa [unit109, neg11, neg0] using c323
  have unit107 : (z 107 = true) := by
    simpa [unit108, neg20, unit109] using c273
  have unit106 : (z 106 = true) := by
    simpa [unit107, neg10, unit108] using c223
  have unit105 : (z 105 = true) := by
    simpa [unit106, neg9, unit107] using c173
  have unit104 : (z 104 = true) := by
    simpa [unit105, neg8, unit106] using c123
  have unit103 : (z 103 = true) := by
    simpa [unit104, neg7, unit105] using c71
  have unit153 : (z 153 = true) := by
    simpa [unit103, neg6, unit104] using c19
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg5, unit103, neg7] using c26
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg4, unit153, neg6] using c2530
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, neg4, unit254] using c2487
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg3, unit202, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, neg3, neg2] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg18, unit251, neg2] using c2346
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit111 : (z 111 = true) := by
    simpa [unit300, unit301, unit251, unit252, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, neg0, unit109, neg1, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg21, neg22] using c2802
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit161, unit109, unit111] using c372
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit202, unit203, unit153] using c2836
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg18, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit297, unit298, unit248, neg18] using c2840
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit297, unit298, unit248, unit249, unit200] using c2841
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg16, unit296, unit298] using c2093
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit246, unit296, unit295, unit299, unit249, unit250, unit200, unit59, unit301, unit253, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, unit109, neg16] using c2849
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit246, unit299, unit248, unit249, unit200, unit253, unit203, unit204, unit153, unit103] using c2853
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit242, unit297, unit249, unit250, unit200, unit59, unit253, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, unit109, neg18] using c2854
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit245, unit197, unit242, unit246, unit296, unit295, unit200, unit111, unit253, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, neg0, unit109, neg1, neg12, neg13, neg14, neg15, neg17, neg18, neg19, neg21, neg22] using c2856
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit249, unit197, unit199] using c2227
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c2325
  have unit144 : (z 144 = true) := by
    simpa [unit199, unit196, unit197, unit249, unit200, unit203, unit204, unit153, unit103] using c2843
  have unit151 : (z 151 = true) := by
    simpa [unit203, unit202, unit201] using c2429
  have unit150 : (z 150 = true) := by
    simpa [unit200, unit201, unit202] using c2378
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit203, unit151, unit153] using c2472
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit153] using c2468
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit201, unit151] using c2373
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit204, unit152, unit103] using c2522
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, unit103] using c11
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit151] using c2416
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, unit103, unit106] using c2676
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2360
  have unit97 : (z 97 = true) := by
    simpa [unit99, unit100] using c2629
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit56] using c159
  have unit148 : (z 148 = true) := by
    simpa [unit98, unit149, unit150] using c2320
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, unit55] using c210
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit94 : (z 94 = true) := by
    simpa [unit146, unit145, unit144] using c2121
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c409
  have unit112 : (z 112 = true) := by
    simpa [unit60, unit111, neg0] using c421
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit112] using c465
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c510
  have unit164 : (z 164 = true) := by
    simpa [neg21, neg17, unit112] using c477
  have unit113 : (z 113 = true) := by
    simpa [unit112, neg1, unit111] using c474
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit114 : (z 114 = true) := by
    simpa [unit62, unit113, unit112] using c521
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg13, unit164] using c576
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit243, unit141, unit193] using c1930
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit115 : (z 115 = true) := by
    simpa [unit63, unit114, unit113] using c571
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit166, unit64, unit114] using c622
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit167 : (z 167 = true) := by
    simpa [unit166, neg13] using c625
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit116, unit166, unit167] using c678
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, neg22, unit219] using c736
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit119 : (z 119 = true) := by
    simpa [unit169, unit117, unit67] using c769
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit190, unit88, unit140] using c1822
  have unit222 : (z 222 = true) := by
    simpa [neg12, unit220] using c833
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit220, unit274, neg12, neg15, neg22] using c2645
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit171 : (z 171 = true) := by
    simpa [neg12, unit169, unit119] using c827
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit138, unit190, unit189] using c1779
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1768
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit223 : (z 223 = true) := by
    simpa [unit273, neg12, unit171] using c885
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1709
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit121] using c915
  have unit135 : (z 135 = true) := by
    simpa [unit187, unit137, unit85] using c1669
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit86, unit85, unit136] using c1666
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c960
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit84, unit85] using c1610
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c1009
  have unit124 : (z 124 = true) := by
    simpa [unit72, unit123, unit122] using c1021
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit124] using c1065
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit236, unit134, unit186] using c1580
  have unit82 : (z 82 = true) := by
    simpa [unit83, unit84] using c1559
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit175, unit73, unit123] using c1072
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c1110
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit184, unit82, unit134] using c1522
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit125, unit175, unit176] using c1128
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c1159
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c1468
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c1176
  have unit128 : (z 128 = true) := by
    simpa [unit178, unit126, unit76] using c1219
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit131, unit183, unit182] using c1429
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit178, unit228, unit229] using c1236
  have unit180 : (z 180 = true) := by
    simpa [unit230, unit178, unit128] using c1277
  simpa [unit181, unit180, unit182] using c1376

theorem derive51_2858 (z : ℕ → Bool)
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2758 : (z 163 = true) ∨ ¬ (z 160 = true) ∨ (z 165 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true) ∨ (z 211 = true) ∨ (z 215 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    (c2857 : ¬ (z 110 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 303 = true) ∨ (z 304 = true) ∨ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 159 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 160 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 257 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 256 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit306 : (z 306 = true) := by
    simpa [neg18, neg5] using c37
  have unit159 : (z 159 = true) := by
    simpa [neg10, neg11, neg16] using c287
  have unit158 : (z 158 = true) := by
    simpa [unit159, neg11, neg0] using c281
  have unit157 : (z 157 = true) := by
    simpa [unit158, neg16, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg17, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg15, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg14, unit156] using c79
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg5, unit155, neg15] using c86
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg18, unit154, neg14] using c34
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, neg18, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg8, unit254, unit306] using c2496
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit163 : (z 163 = true) := by
    simpa [neg0, neg2, neg7, unit159, neg10, neg13] using c2758
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg7, unit163] using c426
  have unit109 : (z 109 = true) := by
    simpa [unit161, neg0, unit159] using c329
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit163, unit303, unit304, unit255, unit205, unit154, unit155, unit156, unit157, unit158, neg0, neg1, neg2, neg3, neg4, neg6, neg7, neg8, neg9, unit159, neg12, neg19] using c2857
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, unit163] using c473
  have unit164 : (z 164 = true) := by
    simpa [neg12, neg7, unit112] using c477
  simpa [unit113, neg2, unit164, unit163] using c529

theorem derive51_2859 (z : ℕ → Bool)
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg0, neg2] using c326
  simpa [unit161, neg0, neg1] using c375

theorem derive51_2860 (z : ℕ → Bool)
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c2858 : ¬ (z 160 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 257 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 256 = true) ∨ (z 218 = true))
    : (z 165 = true) ∨ (z 270 = true) ∨ (z 257 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 256 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit159 : (z 159 = true) := by
    simpa [neg7, neg8, neg13] using c287
  have unit160 : (z 160 = true) := by
    simpa [neg4, unit159] using c2859
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg9, neg10] using c534
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg16] using c2746
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg0, neg9, neg10] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg0, unit271, neg16, neg10, neg9] using c2636
  simpa [unit160, unit221, neg0, unit217, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, unit214, neg9, neg11, neg12, neg13, neg14, neg15, neg16] using c2858

theorem derive51_2861 (z : ℕ → Bool)
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2635 : ¬ (z 165 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 163 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true))
    (c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c867 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c923 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 122 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c1029 : (z 123 = true) ∨ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true))
    (c1017 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1085 : (z 277 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1073 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 125 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c1184 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c1179 : (z 126 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1230 : (z 229 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2178 : (z 146 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1317 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c1435 : (z 284 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1548 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 285 = true))
    (c1540 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    : (z 161 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 303 = true) ∨ (z 304 = true) ∨ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 272 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit254 : (z 254 = true) := by
    simpa [neg7, neg8] using c2533
  have unit160 : (z 160 = true) := by
    simpa [neg14, neg17] using c2859
  have unit109 : (z 109 = true) := by
    simpa [neg0, unit160, neg17] using c329
  have unit163 : (z 163 = true) := by
    simpa [neg14, neg0] using c425
  have unit164 : (z 164 = true) := by
    simpa [unit163, neg4] using c526
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg4, unit163, neg18, neg14] using c2635
  have unit166 : (z 166 = true) := by
    simpa [neg4, neg19, unit164] using c582
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg18, unit163, neg4] using c530
  have unit112 : (z 112 = true) := by
    simpa [neg14, unit163, unit164] using c478
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit110, unit109, unit160] using c324
  have unit167 : (z 167 = true) := by
    simpa [unit166, neg3, neg4] using c632
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c268
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit114, unit115, unit166] using c623
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c217
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit168 : (z 168 = true) := by
    simpa [unit116, unit167, unit166] using c679
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, neg11] using c174
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit169 : (z 169 = true) := by
    simpa [unit117, unit168, unit167] using c729
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit169] using c773
  have unit221 : (z 221 = true) := by
    simpa [neg20, neg2, unit169] using c785
  have unit170 : (z 170 = true) := by
    simpa [unit169, neg1, unit168] using c782
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, neg9] using c20
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c818
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c867
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit273 : (z 273 = true) := by
    simpa [neg15, neg20, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, neg12, neg1] using c840
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg8, unit103, neg10] using c26
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit151 : (z 151 = true) := by
    simpa [unit153, unit103] using c2735
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit172] using c923
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg13, unit222, neg12] using c896
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, neg9] using c2526
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c968
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, neg7, unit254] using c2487
  have unit174 : (z 174 = true) := by
    simpa [unit122, unit173, unit172] using c979
  have unit175 : (z 175 = true) := by
    simpa [unit123, unit174, unit173] using c1029
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c1017
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg6, unit202, unit254] using c2438
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit201 : (z 201 = true) := by
    simpa [unit253, unit203, unit151] using c2427
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit227 : (z 227 = true) := by
    simpa [unit277, unit225, unit175] using c1085
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit175] using c1073
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, neg6, neg5] using c2395
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit200 : (z 200 = true) := by
    simpa [unit150, unit201, unit202] using c2378
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit176, unit226] using c1138
  have unit279 : (z 279 = true) := by
    simpa [neg15, unit277, unit227] using c1143
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit227, unit175] using c1132
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg15, unit251, neg5] using c2346
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, unit201] using c2331
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit227] using c1184
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c1167
  have unit178 : (z 178 = true) := by
    simpa [unit126, unit177, unit176] using c1179
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit229, unit127, unit177] using c1230
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit178] using c1223
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit197 : (z 197 = true) := by
    simpa [unit147, unit198, unit199] using c2228
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit282 : (z 282 = true) := by
    simpa [neg15, unit280, unit230] using c1293
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c1276
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit179, unit229, unit230] using c1286
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c1268
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit196 : (z 196 = true) := by
    simpa [unit146, unit197, unit198] using c2178
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c1317
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit233 : (z 233 = true) := by
    simpa [unit283, unit231, unit181] using c1385
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c1392
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit283] using c1441
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit181] using c1373
  have unit182 : (z 182 = true) := by
    simpa [unit232, unit180, unit130] using c1377
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit296 : (z 296 = true) := by
    simpa [neg13, unit298, unit246] using c2093
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit234 : (z 234 = true) := by
    simpa [unit284, unit232, unit182] using c1435
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c1418
  have unit183 : (z 183 = true) := by
    simpa [unit131, unit182, unit181] using c1429
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg15, unit245, unit297] using c2046
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit286 : (z 286 = true) := by
    simpa [neg13, unit284, unit234] using c1493
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, unit233] using c1490
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c1467
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit234, unit182] using c1482
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit235, unit183] using c1532
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit193] using c1974
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit287 : (z 287 = true) := by
    simpa [unit286, neg16, unit285] using c1548
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit286, unit234] using c1540
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit184] using c1523
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit236, unit184] using c1582
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit191 : (z 191 = true) := by
    simpa [unit141, unit192, unit193] using c1928
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1918
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg15, unit236, unit286] using c1596
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit287, unit235] using c1590
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c1568
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit288, unit186, unit236] using c1638
  have unit190 : (z 190 = true) := by
    simpa [unit140, unit191, unit192] using c1878
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit237, unit185] using c1632
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1617
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit189] using c1726
  simpa [unit238, unit136, unit186, unit188] using c1680

theorem derive51_2862 (z : ℕ → Bool)
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2756 : ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c353 : (z 262 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2860 : (z 165 = true) ∨ (z 270 = true) ∨ (z 257 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 256 = true) ∨ (z 218 = true))
    (c585 : (z 267 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2861 : (z 161 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 303 = true) ∨ (z 304 = true) ∨ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 272 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ (z 271 = true))
    (c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true))
    (c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c680 : (z 218 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c786 : (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true))
    (c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1029 : (z 123 = true) ∨ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c1040 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1494 : (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 286 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1690 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 237 = true))
    : (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit209 : (z 209 = true) := by
    simpa [neg4, neg5] using c2745
  have unit216 : (z 216 = true) := by
    simpa [neg4, neg5, neg6] using c2755
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg3, unit216, unit209, neg6] using c2756
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg3, unit216] using c534
  have unit258 : (z 258 = true) := by
    simpa [neg5] using c2744
  have unit207 : (z 207 = true) := by
    simpa [neg4, neg5, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg4] using c139
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg5] using c2558
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg6] using c2746
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg0, neg1] using c334
  have unit159 : (z 159 = true) := by
    simpa [neg0, neg1, unit209] using c287
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, unit209] using c290
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, neg0, neg2] using c2757
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c291
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit307 : (z 307 = true) := by
    simpa [neg4, unit258, unit260] using c196
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit261, unit260, neg5] using c248
  have unit266 : (z 266 = true) := by
    simpa [neg2, unit264] using c491
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c435
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit262, unit308, unit307] using c353
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, neg2, unit266] using c544
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit309, unit207, neg5] using c146
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg6, unit268, unit269] using c694
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit160 : (z 160 = true) := by
    simpa [unit162, unit159] using c2859
  have unit158 : (z 158 = true) := by
    simpa [unit159, neg1, unit160] using c281
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg4, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit257, unit155, unit207] using c86
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit308, unit254, unit306] using c2496
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit165 : (z 165 = true) := by
    simpa [unit270, unit257, unit309, unit162, unit308, unit307, neg0, neg1, neg3, unit216, unit206, unit207, unit209, neg4, unit256, neg6] using c2860
  have unit217 : (z 217 = true) := by
    simpa [unit267, neg3, unit165] using c585
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg6, unit217] using c684
  have unit220 : (z 220 = true) := by
    simpa [unit219, neg6] using c733
  have unit161 : (z 161 = true) := by
    simpa [unit220, unit219, unit217, unit165, unit303, unit304, unit255, unit205, unit154, unit155, unit157, unit272, unit309, unit162, unit308, unit307, unit159, neg3, unit216, unit271] using c2861
  have unit166 : (z 166 = true) := by
    simpa [neg6, unit217, unit216] using c637
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit110 : (z 110 = true) := by
    simpa [unit162, unit161, unit160] using c379
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg0, unit159, unit161] using c330
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit216, unit166] using c581
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit217, unit165] using c632
  have unit113 : (z 113 = true) := by
    simpa [unit163, unit164, unit165] using c528
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c318
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c267
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit112, unit113, unit164] using c523
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit158] using c224
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit167] using c673
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg6, unit116, unit166] using c680
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit155] using c72
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit169, unit219, unit220] using c786
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit204 : (z 204 = true) := by
    simpa [unit103, unit154, unit155] using c24
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  have unit203 : (z 203 = true) := by
    simpa [unit153, unit204, unit154] using c2528
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit171 : (z 171 = true) := by
    simpa [unit221, unit169, unit119] using c827
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit170] using c823
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit203] using c2474
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  have unit253 : (z 253 = true) := by
    simpa [unit305, unit255, unit203] using c2485
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit201 : (z 201 = true) := by
    simpa [unit151, unit202, unit203] using c2428
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, unit202, unit254] using c2438
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit222, unit172] using c935
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit173] using c973
  have unit200 : (z 200 = true) := by
    simpa [unit150, unit201, unit202] using c2378
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit253] using c2384
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit276 : (z 276 = true) := by
    simpa [unit308, unit274, unit224] using c993
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c1018
  have unit175 : (z 175 = true) := by
    simpa [unit123, unit174, unit173] using c1029
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit251, unit149, unit201] using c2330
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit276, unit224] using c1040
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit309, unit225, unit275] using c1046
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c1067
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit277, unit175, unit225] using c1088
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit199, unit251, unit250] using c2287
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit176] using c1123
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit176, unit226] using c1138
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c1176
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c1168
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit196 : (z 196 = true) := by
    simpa [unit248, unit198, unit146] using c2177
  have unit247 : (z 247 = true) := by
    simpa [unit299, unit249, unit197] using c2185
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit178, unit228, unit229] using c1236
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c1225
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit195 : (z 195 = true) := by
    simpa [unit145, unit196, unit197] using c2128
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit230, unit229] using c1284
  have unit180 : (z 180 = true) := by
    simpa [unit230, unit178, unit128] using c1277
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit179] using c1273
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit246, unit196] using c2081
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit144, unit143, unit194] using c2024
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit230] using c1333
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit181 : (z 181 = true) := by
    simpa [unit129, unit180, unit179] using c1329
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c1318
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c1392
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit283] using c1441
  have unit233 : (z 233 = true) := by
    simpa [unit283, unit231, unit181] using c1385
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit232, unit180] using c1382
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c1367
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit284, unit182, unit232] using c1438
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit233, unit181] using c1432
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit182] using c1423
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit140, unit192] using c1880
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit234, unit284, unit285] using c1494
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  have unit184 : (z 184 = true) := by
    simpa [unit132, unit183, unit182] using c1479
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c1468
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, unit294, unit293] using c1895
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit285] using c1542
  have unit185 : (z 185 = true) := by
    simpa [unit133, unit184, unit183] using c1529
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit288 : (z 288 = true) := by
    simpa [unit287, unit286] using c1591
  have unit237 : (z 237 = true) := by
    simpa [unit287, unit235, unit185] using c1585
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit289 : (z 289 = true) := by
    simpa [unit288, unit290] using c1692
  simpa [unit239, unit238, unit289, unit237] using c1690

theorem derive51_2863 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c398 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 262 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c97 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    : ¬ (z 262 = true) ∨ (z 309 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit258 : (z 258 = true) := by
    simpa [neg5] using c2744
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, neg4, neg0] using c296
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg3, neg2, neg0] using c398
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, neg5, unit258] using c198
  simpa [unit308, unit307, neg1] using c97

theorem derive51_2864 (z : ℕ → Bool)
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c2753 : ¬ (z 261 = true) ∨ (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    : (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true) ∨ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit308 : (z 308 = true) := by
    simpa [neg0, neg1, neg2] using c393
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg3, neg0, neg4, neg5] using c2753
  have unit260 : (z 260 = true) := by
    simpa [unit261, neg0] using c291
  simpa [unit261, unit260, unit308, neg5] using c248

theorem derive51_2865 (z : ℕ → Bool)
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2862 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2864 : (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true) ∨ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c398 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 262 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    : ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit216 : (z 216 = true) := by
    simpa [neg3, neg4, neg5] using c2755
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg2, unit216] using c534
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg2] using c483
  have unit209 : (z 209 = true) := by
    simpa [neg3, neg4] using c2745
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c2862
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit213] using c384
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, unit213, unit212] using c440
  have unit162 : (z 162 = true) := by
    simpa [unit214, unit213, unit212] using c437
  have unit263 : (z 263 = true) := by
    simpa [unit264, neg1] using c441
  have unit262 : (z 262 = true) := by
    simpa [unit264, unit212, neg1, neg3, neg4] using c2864
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit264, unit263, unit262] using c398
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, neg4] using c246
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c288
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, neg3, neg0] using c238
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit162] using c376
  simpa [unit159, unit160, unit211, unit161] using c331

theorem derive51_2866 (z : ℕ → Bool)
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2865 : ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    : (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3, neg4] using c2755
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, unit216] using c534
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg1] using c483
  have unit209 : (z 209 = true) := by
    simpa [neg2, neg3] using c2745
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c2865
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit212, unit213] using c389
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, unit213, unit212] using c440
  simpa [unit264, unit263, neg0] using c441

theorem derive51_2867 (z : ℕ → Bool)
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit267 : (z 267 = true) := by
    simpa [neg0, neg2] using c591
  simpa [neg0, neg1, unit267] using c542

theorem derive51_2868 (z : ℕ → Bool)
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c2756 : ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c2866 : (z 265 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c545 : (z 215 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit216 : (z 216 = true) := by
    simpa [neg1, neg2, neg3] using c2755
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2] using c2745
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3] using c2746
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, unit216, unit209, neg3] using c2756
  have unit265 : (z 265 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2866
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit268] using c2867
  have unit267 : (z 267 = true) := by
    simpa [neg0, unit266, unit265] using c545
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit268, unit267, unit266] using c598
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg0, unit216, unit267] using c589
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit309, unit269, unit271] using c743
  simpa [neg3, unit217, unit219] using c683

theorem derive51_2869 (z : ℕ → Bool)
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    : (z 212 = true) ∨ (z 211 = true) ∨ (z 260 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit210 : (z 210 = true) := by
    simpa [neg1, neg0] using c333
  have unit162 : (z 162 = true) := by
    simpa [neg0, neg3, neg5] using c436
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg2, neg8, unit210] using c238
  have unit159 : (z 159 = true) := by
    simpa [neg1, unit210, neg7] using c287
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, neg3] using c431
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  simpa [unit164, unit165, neg6, neg4] using c581

theorem derive51_2870 (z : ℕ → Bool)
    (c2868 : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    (c652 : (z 268 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c2869 : (z 212 = true) ∨ (z 211 = true) ∨ (z 260 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    : ¬ (z 267 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit215 : (z 215 = true) := by
    simpa [neg2, neg3, neg4] using c2868
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3, neg4] using c2755
  have unit209 : (z 209 = true) := by
    simpa [neg2, neg3] using c2745
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit266 : (z 266 = true) := by
    simpa [neg1, neg0] using c542
  have unit308 : (z 308 = true) := by
    simpa [unit215, neg1, neg0] using c546
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg0, unit215] using c590
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, neg4] using c2705
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit266, unit216] using c539
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit268, neg0, unit266] using c598
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit268, unit309, unit308] using c652
  have unit166 : (z 166 = true) := by
    simpa [neg4, unit217, unit216] using c637
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg1, unit215] using c489
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit309, unit213, neg1] using c446
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit307, neg2, unit258] using c196
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit307, unit214, unit266] using c496
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, neg3] using c242
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit307, unit261, unit263] using c343
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit260, unit213, unit166, unit214, unit216, unit209, neg2] using c2869
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c438
  have unit161 : (z 161 = true) := by
    simpa [unit211, unit212, unit213] using c386
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit166] using c576
  simpa [unit163, unit164, unit215, unit165] using c531

theorem derive51_2871 (z : ℕ → Bool)
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c497 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 266 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    : ¬ (z 217 = true) ∨ (z 261 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit214 : (z 214 = true) := by
    simpa [neg5, neg2, neg6] using c539
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg4, neg5] using c489
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg3, neg2, neg4] using c548
  have unit166 : (z 166 = true) := by
    simpa [neg8, neg0, neg6] using c637
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg3, neg5, neg0] using c588
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c576
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c525
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit214] using c482
  have unit212 : (z 212 = true) := by
    simpa [unit162, unit213, unit214] using c436
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c426
  have unit211 : (z 211 = true) := by
    simpa [unit161, unit212, unit213] using c386
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c375
  have unit210 : (z 210 = true) := by
    simpa [neg7, unit211] using c284
  have unit262 : (z 262 = true) := by
    simpa [unit160, unit210, unit212] using c338
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit308, unit212, unit262] using c396
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, neg4] using c442
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit264, neg4, neg2] using c497
  simpa [unit307, neg1, unit263, unit211] using c343

theorem derive51_2872 (z : ℕ → Bool)
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c497 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 266 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    : (z 263 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 165 = true) ∨ (z 261 = true) ∨ (z 308 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit213 : (z 213 = true) := by
    simpa [neg5, neg7, neg8] using c489
  have unit262 : (z 262 = true) := by
    simpa [neg3, neg0] using c341
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg4, neg1, unit262] using c396
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit264, neg7, neg6] using c497
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, neg1, neg5] using c438
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit307, neg3, neg0] using c343
  have unit161 : (z 161 = true) := by
    simpa [unit211, neg1, unit213] using c386
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  simpa [unit163, unit164, neg8, neg2] using c531

theorem derive51_2873 (z : ℕ → Bool)
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 263 = true) ∨ ¬ (z 213 = true) ∨ (z 308 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg5] using c442
  have unit309 : (z 309 = true) := by
    simpa [neg1, neg0, neg5] using c446
  have unit307 : (z 307 = true) := by
    simpa [neg3, unit264, neg4] using c496
  simpa [neg2, unit307, unit309] using c98

theorem derive51_2874 (z : ℕ → Bool)
    (c2870 : ¬ (z 267 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2868 : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c2871 : ¬ (z 217 = true) ∨ (z 261 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2873 : ¬ (z 263 = true) ∨ ¬ (z 213 = true) ∨ (z 308 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c2872 : (z 263 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 165 = true) ∨ (z 261 = true) ∨ (z 308 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c2870
  have unit215 : (z 215 = true) := by
    simpa [neg2, neg3, neg4] using c2868
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3, neg4] using c2755
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit209 : (z 209 = true) := by
    simpa [neg2, neg3] using c2745
  have unit207 : (z 207 = true) := by
    simpa [neg2, neg3, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg2] using c139
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg0, unit216] using c539
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit267, neg0, neg1] using c548
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg1, unit215] using c489
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, neg3] using c246
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit261, neg0, unit267, neg1, unit215, unit216, unit209, neg4] using c2871
  have unit165 : (z 165 = true) := by
    simpa [unit217, unit216, unit215] using c587
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit213, unit308, unit214, neg0, neg1] using c2873
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit263] using c341
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit263, unit165, unit261, unit308, unit214, neg0, neg1, unit215] using c2872
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c333
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, neg3, unit258] using c198
  have unit159 : (z 159 = true) := by
    simpa [unit211, unit210, unit209] using c287
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, neg2, unit210] using c238
  have unit309 : (z 309 = true) := by
    simpa [unit307, unit308] using c45
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c226
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg3] using c147
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit158] using c175
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit207] using c132
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c74
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit255 : (z 255 = true) := by
    simpa [unit154, unit205, unit206] using c32
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit154, unit204, unit255] using c2532
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, unit307, unit308] using c2698
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  simpa [unit202, unit201, unit203] using c2425

theorem derive51_2875 (z : ℕ → Bool)
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c2870 : ¬ (z 267 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2874 : ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c2703 : (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c2701 : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    : ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3] using c2746
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2870
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2874
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit266] using c591
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit267, unit266, unit268, neg3] using c2703
  have unit270 : (z 270 = true) := by
    simpa [unit271, neg3, unit268] using c2701
  simpa [unit269, unit268, unit270] using c692

theorem derive51_2876 (z : ℕ → Bool)
    (c2875 : ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2868 : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    : (z 266 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg1, neg2, neg3] using c2875
  have unit215 : (z 215 = true) := by
    simpa [neg1, neg2, neg3] using c2868
  have unit216 : (z 216 = true) := by
    simpa [neg1, neg2, neg3] using c2755
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2] using c2745
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c2558
  have unit267 : (z 267 = true) := by
    simpa [neg0, unit265] using c541
  have unit264 : (z 264 = true) := by
    simpa [unit265, neg0] using c491
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit267, unit215] using c590
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg3, unit217, unit216] using c640
  have unit309 : (z 309 = true) := by
    simpa [neg0, unit268, unit216] using c593
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, neg2] using c147
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit265, unit264, unit309] using c448
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit256, unit257, unit258] using c95
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c392
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, neg2] using c246
  simpa [unit262, unit261, unit263] using c341

theorem derive51_2877 (z : ℕ → Bool)
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    : ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 214 = true) ∨ (z 265 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg4, neg0, neg5] using c488
  have unit162 : (z 162 = true) := by
    simpa [neg1, neg0, neg3] using c436
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  simpa [unit164, unit165, neg6, neg2] using c581

theorem derive51_2878 (z : ℕ → Bool)
    (c2875 : ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2876 : (z 266 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2755 : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2868 : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c547 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 267 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c97 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c347 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 263 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2877 : ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 214 = true) ∨ (z 265 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c948 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 273 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1346 : (z 309 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1997 : (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 296 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1494 : (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 286 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 267 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg1, neg2, neg3] using c2875
  have unit266 : (z 266 = true) := by
    simpa [neg1, neg2, neg3] using c2876
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c492
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit216 : (z 216 = true) := by
    simpa [neg1, neg2, neg3] using c2755
  have unit215 : (z 215 = true) := by
    simpa [neg1, neg2, neg3] using c2868
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit266, unit216] using c539
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, neg3] using c2705
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2] using c2745
  have unit207 : (z 207 = true) := by
    simpa [neg1, neg2, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg1] using c139
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c2558
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3] using c2746
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit265, unit266, neg0] using c547
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg0, unit215] using c590
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit268, neg0, unit266] using c598
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, neg0] using c642
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, neg2] using c246
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg3, unit217] using c684
  have unit166 : (z 166 = true) := by
    simpa [neg3, unit217, unit216] using c637
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit309, unit207, neg2] using c146
  have unit307 : (z 307 = true) := by
    simpa [unit308, unit309] using c97
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit220 : (z 220 = true) := by
    simpa [unit219, neg3] using c733
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit307, unit258] using c198
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit307, unit263] using c347
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit260, neg1] using c240
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit166, unit214, unit265, unit215, unit216] using c2877
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit214, unit215] using c486
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c288
  have unit160 : (z 160 = true) := by
    simpa [unit212, unit211, unit210] using c337
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c276
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c225
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, neg1] using c182
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c126
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit216, unit166] using c581
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c73
  have unit205 : (z 205 = true) := by
    simpa [unit155, unit206, unit207] using c84
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit155, unit154, unit205] using c28
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit205] using c2534
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit255] using c2483
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit252 : (z 252 = true) := by
    simpa [unit304, unit254, unit202] using c2435
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit202, unit253] using c2432
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit274 : (z 274 = true) := by
    simpa [unit309, unit272, unit222] using c893
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit171, unit172, unit223] using c931
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, unit252] using c2393
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit307, unit273] using c948
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit302, unit252] using c2339
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit308, unit224, unit274] using c996
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit226 : (z 226 = true) := by
    simpa [unit174, unit225, unit224] using c1037
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit199, unit250] using c2282
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit277, unit175, unit225] using c1088
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit174, unit175, unit226] using c1081
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit229] using c1231
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit245 : (z 245 = true) := by
    simpa [unit195, unit246, unit247] using c2086
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c1276
  have unit282 : (z 282 = true) := by
    simpa [unit308, unit280, unit230] using c1293
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit281, unit229] using c1290
  have unit244 : (z 244 = true) := by
    simpa [unit194, unit245, unit246] using c2036
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit244] using c1982
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit232 : (z 232 = true) := by
    simpa [unit180, unit231, unit230] using c1337
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit309, unit231, unit281] using c1346
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit307, unit296] using c1997
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit283, unit181, unit231] using c1388
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit232] using c1381
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c1392
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit283] using c1441
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit241 : (z 241 = true) := by
    simpa [unit191, unit242, unit243] using c1886
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, unit232] using c1434
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c1426
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit234, unit284, unit285] using c1494
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c1475
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit285] using c1542
  have unit236 : (z 236 = true) := by
    simpa [unit286, unit234, unit184] using c1535
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit238] using c1634
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  simpa [unit309, unit287, unit289, unit237] using c1643

theorem derive51_2879 (z : ℕ → Bool)
    (c2868 : (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2875 : ¬ (z 265 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2876 : (z 266 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2878 : ¬ (z 267 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c398 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 262 = true))
    (c2753 : ¬ (z 261 = true) ∨ (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit215 : (z 215 = true) := by
    simpa [neg0, neg1, neg2] using c2868
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg0, neg1, neg2] using c2875
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg1, neg2] using c2876
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c492
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg0, neg1, neg2] using c2878
  have unit308 : (z 308 = true) := by
    simpa [unit265, unit267, unit215] using c543
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit308] using c398
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit265, unit262, neg0, neg1] using c2753
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c291
  simpa [unit261, unit260, unit308, neg1] using c248

theorem derive51_2880 (z : ℕ → Bool)
    (c398 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 262 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 308 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg2, neg1, neg0] using c398
  have unit261 : (z 261 = true) := by
    simpa [neg3, neg0, neg4] using c248
  simpa [unit262, unit261, neg1] using c342

theorem derive51_2881 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2880 : ¬ (z 308 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg3, neg4, unit258] using c195
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg1, neg2, unit260, neg4] using c2880
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, neg0, neg2] using c393
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1] using c342
  have unit209 : (z 209 = true) := by
    simpa [unit261, unit260, neg4] using c245
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg3, unit209, neg4, unit258] using c2724
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  simpa [unit211, unit210, unit212] using c333

theorem derive51_2882 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2880 : ¬ (z 308 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c2881 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    : (z 264 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg2, neg3, unit258] using c195
  have unit263 : (z 263 = true) := by
    simpa [neg0, neg1] using c441
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit263, neg0, unit260, neg3] using c2880
  have unit262 : (z 262 = true) := by
    simpa [unit263, neg0, neg2, neg3] using c2881
  have unit212 : (z 212 = true) := by
    simpa [neg0, unit263, unit262] using c395
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit262] using c292
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit308, neg3, unit261] using c246
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg2] using c233
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit212] using c334
  simpa [unit209, unit210, unit261, unit211] using c289

theorem derive51_2883 (z : ℕ → Bool)
    (c2882 : (z 264 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    : ¬ (z 262 = true) ∨ (z 308 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit264 : (z 264 = true) := by
    simpa [neg2, neg3, neg4] using c2882
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg3, neg4, unit258] using c195
  have unit261 : (z 261 = true) := by
    simpa [unit260, neg0] using c292
  have unit263 : (z 263 = true) := by
    simpa [neg0, unit264] using c392
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg1, neg4, unit261] using c246
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit264, unit263] using c448
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg3] using c233
  simpa [unit309, unit210, unit260, neg0] using c296

theorem derive51_2884 (z : ℕ → Bool)
    (c2882 : (z 264 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c445 : (z 213 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit264 : (z 264 = true) := by
    simpa [neg2, neg3, neg4] using c2882
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg3, neg4, unit258] using c195
  have unit213 : (z 213 = true) := by
    simpa [neg2, unit264, neg0] using c445
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, neg0] using c342
  have unit212 : (z 212 = true) := by
    simpa [neg1, neg0, unit264] using c394
  have unit211 : (z 211 = true) := by
    simpa [unit212, neg0, unit213] using c389
  have unit209 : (z 209 = true) := by
    simpa [unit261, unit260, neg4] using c245
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit211] using c284
  simpa [neg3, unit210, unit209, neg4, unit258] using c2724

theorem derive51_2885 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2883 : ¬ (z 262 = true) ∨ (z 308 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2884 : ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    : (z 308 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg2, neg3, unit258] using c195
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2883
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, neg1, neg2, neg3] using c2884
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c341
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, neg3, unit261] using c246
  have unit210 : (z 210 = true) := by
    simpa [unit262, unit261, unit260] using c295
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit262, unit261, unit260] using c298
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit309, unit263, neg1] using c443
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  simpa [unit212, unit211, unit213] using c383

theorem derive51_2886 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2882 : (z 264 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2885 : (z 308 = true) ∨ (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c397 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 264 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg1, neg2, unit258] using c195
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c2558
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg1, neg2] using c2882
  have unit308 : (z 308 = true) := by
    simpa [neg0, neg1, neg2] using c2885
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit308, unit258] using c95
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit308, neg2] using c248
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, neg2] using c144
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit257, unit258, neg2] using c147
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg1, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg1] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit308, unit264] using c397
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit309, unit263, neg0] using c443
  simpa [unit212, unit211, unit213] using c383

theorem derive51_2887 (z : ℕ → Bool)
    (c2879 : ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c802 : (z 271 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    : ¬ (z 308 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1, neg2] using c2879
  have unit265 : (z 265 = true) := by
    simpa [unit208, neg1] using c2886
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2744
  have unit260 : (z 260 = true) := by
    simpa [unit208, neg1, unit258] using c195
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c2558
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg2] using c2746
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg0, unit258] using c95
  have unit261 : (z 261 = true) := by
    simpa [unit260, neg0, neg1] using c248
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, neg1] using c144
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit257, unit258, neg1] using c147
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit271, unit309, neg0] using c802
  have unit266 : (z 266 = true) := by
    simpa [unit209, neg1, unit258, unit265] using c2723
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit267 : (z 267 = true) := by
    simpa [unit266, neg0, unit265] using c548
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c496
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, unit267] using c589
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, neg2] using c2705
  have unit219 : (z 219 = true) := by
    simpa [neg2, unit217] using c683
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  simpa [unit309, unit269, unit271, unit219] using c743

theorem derive51_2888 (z : ℕ → Bool)
    (c2887 : ¬ (z 308 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2879 : ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c2712 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 308 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c545 : (z 215 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    : (z 263 = true) ∨ (z 262 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg2, neg3] using c2887
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2, neg3] using c2879
  have unit265 : (z 265 = true) := by
    simpa [unit208, neg2] using c2886
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2744
  have unit260 : (z 260 = true) := by
    simpa [unit208, neg2, unit258] using c195
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3] using c2746
  have unit261 : (z 261 = true) := by
    simpa [neg1, neg0] using c341
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg1] using c391
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit308, neg2, unit261] using c246
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit261, unit260] using c298
  have unit266 : (z 266 = true) := by
    simpa [neg1, unit261, unit308, unit260, unit265] using c2712
  have unit210 : (z 210 = true) := by
    simpa [neg1, unit261, unit260] using c295
  have unit213 : (z 213 = true) := by
    simpa [neg0, unit264, unit265] using c444
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, unit264] using c439
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit267 : (z 267 = true) := by
    simpa [unit215, unit266, unit265] using c545
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, unit267] using c589
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, neg3] using c2705
  have unit219 : (z 219 = true) := by
    simpa [neg3, unit217] using c683
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  simpa [unit309, unit269, unit271, unit219] using c743

theorem derive51_2889 (z : ℕ → Bool)
    (c2879 : ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2888 : (z 263 = true) ∨ (z 262 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    : (z 262 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1, neg2] using c2879
  have unit265 : (z 265 = true) := by
    simpa [unit208, neg1] using c2886
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2744
  have unit260 : (z 260 = true) := by
    simpa [unit208, neg1, unit258] using c195
  have unit263 : (z 263 = true) := by
    simpa [neg0, neg1, neg2] using c2888
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit265] using c442
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit263] using c342
  have unit212 : (z 212 = true) := by
    simpa [neg0, unit263, unit264] using c394
  have unit209 : (z 209 = true) := by
    simpa [unit261, unit260, neg1] using c245
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, neg1, unit258] using c2724
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit266 : (z 266 = true) := by
    simpa [unit214, unit265, unit264] using c495
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg2] using c633
  simpa [unit216, unit215, unit217] using c584

theorem derive51_2890 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2879 : ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2887 : ¬ (z 308 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2889 : (z 262 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg1] using c2879
  have unit260 : (z 260 = true) := by
    simpa [unit208, neg0, unit258] using c195
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg0, neg1] using c2887
  have unit262 : (z 262 = true) := by
    simpa [neg0, neg1] using c2889
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit262] using c292
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit308, neg0, unit261] using c246
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit258] using c140
  have unit309 : (z 309 = true) := by
    simpa [unit210, unit260, unit262] using c296
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit206, unit256, unit258] using c92
  simpa [unit257, unit258, unit309, neg0] using c147

theorem derive51_2891 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c247 : (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 261 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2702 : (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 309 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    : ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg4] using c2890
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, neg1] using c192
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  have unit206 : (z 206 = true) := by
    simpa [unit258, unit257, unit256] using c93
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit259, neg1, neg2] using c247
  have unit209 : (z 209 = true) := by
    simpa [unit259, neg1, neg2] using c244
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg4] using c2746
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg1, neg0] using c239
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1, neg3] using c296
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg2, unit209] using c290
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, unit208] using c138
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit271, neg4, unit309] using c2702
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit308, unit309] using c98
  have unit212 : (z 212 = true) := by
    simpa [unit211, neg3, neg0] using c340
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit259, unit207, unit209] using c188
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit307, unit211, neg2] using c346
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit308, unit212, neg3] using c396
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c441
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit268] using c2867
  have unit214 : (z 214 = true) := by
    simpa [unit264, unit265, unit266] using c494
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit263, unit161, unit211] using c388
  simpa [unit213, unit212, unit214] using c434

theorem derive51_2892 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c247 : (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 261 = true))
    (c2891 : ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    : ¬ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg3] using c2890
  have unit209 : (z 209 = true) := by
    simpa [unit259, neg0, neg1] using c244
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit259, neg0, neg1] using c247
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2891
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : (z 263 = true) := by
    simpa [unit211, neg2, neg1] using c345
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit308, unit212, neg2] using c396
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg3] using c633
  simpa [unit216, unit215, unit217] using c584

theorem derive51_2893 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2892 : ¬ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c297 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 262 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c253 : (z 260 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c2751 : ¬ (z 213 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c2756 : ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    : ¬ (z 209 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg3] using c2890
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, neg2, neg3] using c2892
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c191
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit258] using c90
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit210 : (z 210 = true) := by
    simpa [unit260, neg1, neg2] using c294
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit260, neg1, neg2] using c297
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg1, neg0] using c290
  have unit208 : (z 208 = true) := by
    simpa [unit207, neg0] using c184
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit259, unit207, neg0] using c188
  have unit212 : (z 212 = true) := by
    simpa [unit211, neg2, unit210] using c340
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit260, unit208, unit210] using c238
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit157] using c225
  have unit308 : (z 308 = true) := by
    simpa [unit206, unit256, unit258] using c94
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit309, unit308] using c253
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit307, unit211, neg1] using c346
  have unit213 : (z 213 = true) := by
    simpa [unit161, unit212, unit211] using c387
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, neg2] using c392
  have unit265 : (z 265 = true) := by
    simpa [unit309, unit263, unit213] using c443
  have unit216 : (z 216 = true) := by
    simpa [unit213, unit211, unit210, neg0, neg3] using c2751
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit164, unit214, unit216] using c536
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit215, unit216, neg0, neg3] using c2756
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit268] using c591
  simpa [unit266, unit265, unit267] using c542

theorem derive51_2894 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c2892 : ¬ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true))
    (c297 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 262 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c2893 : ¬ (z 209 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c40 : (z 205 = true) ∨ (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c2701 : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c739 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 220 = true))
    (c2344 : (z 251 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c889 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 223 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c995 : (z 224 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1039 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 226 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2044 : (z 245 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1189 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 229 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1295 : (z 230 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    (c1346 : (z 309 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1790 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1744 : (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg2] using c2890
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg2] using c2746
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, neg1, neg2] using c2892
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit260, neg0, neg1] using c297
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c191
  have unit210 : (z 210 = true) := by
    simpa [unit260, neg0, neg1] using c294
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit258] using c90
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, neg1, neg2] using c2893
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, neg0] using c289
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit258] using c140
  have unit263 : (z 263 = true) := by
    simpa [unit211, neg1, neg0] using c345
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c82
  have unit264 : (z 264 = true) := by
    simpa [unit212, unit263, neg1] using c395
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, unit264] using c439
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit206] using c29
  have unit306 : (z 306 = true) := by
    simpa [unit205, unit256, unit257] using c40
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit205, unit255, unit306] using c2540
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, unit255] using c2484
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit268 : (z 268 = true) := by
    simpa [unit309, unit266, unit216] using c593
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, unit252] using c2393
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, unit267] using c589
  have unit270 : (z 270 = true) := by
    simpa [unit271, neg2, unit268] using c2701
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit253, unit252, unit303] using c2390
  have unit219 : (z 219 = true) := by
    simpa [neg2, unit217] using c683
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg2, unit219, unit270] using c739
  have unit301 : (z 301 = true) := by
    simpa [unit251, unit302, unit303] using c2344
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit220, unit219] using c784
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit220] using c833
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit300 : (z 300 = true) := by
    simpa [unit250, unit301, unit302] using c2294
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit221, unit222, unit273] using c889
  have unit274 : (z 274 = true) := by
    simpa [unit309, unit272, unit222] using c893
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit250, unit249, unit300] using c2240
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit309, unit249, unit301] using c2246
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit275 : (z 275 = true) := by
    simpa [unit223, unit274, unit273] using c945
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit309, unit225, unit275] using c1046
  have unit276 : (z 276 = true) := by
    simpa [unit224, unit275, unit274] using c995
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit225, unit276] using c1039
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit247, unit246, unit297] using c2090
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit295 : (z 295 = true) := by
    simpa [unit245, unit296, unit297] using c2044
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit294 : (z 294 = true) := by
    simpa [unit244, unit295, unit296] using c1994
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit280 : (z 280 = true) := by
    simpa [unit309, unit278, unit228] using c1193
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit227, unit228, unit279] using c1189
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit244, unit243, unit294] using c1940
  have unit281 : (z 281 = true) := by
    simpa [unit229, unit280, unit279] using c1245
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit282 : (z 282 = true) := by
    simpa [unit230, unit281, unit280] using c1295
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit230, unit231, unit282] using c1339
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit309, unit231, unit281] using c1346
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c1384
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c1392
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit283] using c1441
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit241, unit240, unit291] using c1790
  have unit290 : (z 290 = true) := by
    simpa [unit309, unit292, unit240] using c1793
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c1433
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit289 : (z 289 = true) := by
    simpa [unit239, unit290, unit291] using c1744
  have unit286 : (z 286 = true) := by
    simpa [unit309, unit284, unit234] using c1493
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, unit234, unit285] using c1489
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit287 : (z 287 = true) := by
    simpa [unit235, unit286, unit285] using c1545
  simpa [unit309, unit237, unit287, unit289] using c1646

theorem derive51_2895 (z : ℕ → Bool)
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2894 : ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 218 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    : ¬ (z 262 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1] using c2890
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1] using c2894
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, neg0] using c292
  simpa [unit260, unit259, unit261] using c241

theorem derive51_2896 (z : ℕ → Bool)
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg0, neg2] using c176
  simpa [unit158, neg0, neg1] using c225

theorem derive51_2897 (z : ℕ → Bool)
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg1, neg0, neg2] using c1939
  simpa [unit244, neg0, neg3] using c1984

theorem derive51_2919 (z : ℕ → Bool)
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    : ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ ¬ (z 219 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 214 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg7] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, neg4] using c791
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg1, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit220 : (z 220 = true) := by
    simpa [neg0, unit274, neg1, neg4, neg7] using c2645
  have unit168 : (z 168 = true) := by
    simpa [neg7, neg3, unit220] using c736
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg1, unit220] using c834
  have unit169 : (z 169 = true) := by
    simpa [neg1, unit220, neg3] using c787
  have unit164 : (z 164 = true) := by
    simpa [unit168, neg2, neg7, neg6, neg5] using c2648
  have unit223 : (z 223 = true) := by
    simpa [unit222, neg1] using c883
  have unit172 : (z 172 = true) := by
    simpa [unit222, unit223, neg0] using c936
  have unit167 : (z 167 = true) := by
    simpa [unit168, neg3, unit169] using c731
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg2, unit164] using c576
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit222, unit170, unit172] using c880
  have unit116 : (z 116 = true) := by
    simpa [unit166, unit167, unit168] using c678
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit172] using c876
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg1, unit169, unit171] using c830
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c817
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit169] using c774
  simpa [unit117, unit116, unit118] using c718

theorem derive51_2921 (z : ℕ → Bool)
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    : ¬ (z 239 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg6, neg0, neg2] using c1746
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg4] using c1784
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, neg1, neg0] using c1688
  have unit190 : (z 190 = true) := by
    simpa [neg5, neg4, unit240] using c1837
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg3] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, neg4, unit191] using c1831
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  simpa [unit187, unit188, neg0, unit189] using c1731

theorem derive51_2927 (z : ℕ → Bool)
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true) ∨ (z 243 = true) ∨ (z 242 = true) ∨ (z 197 = true) ∨ (z 250 = true) ∨ (z 200 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit244 : (z 244 = true) := by
    simpa [neg4, neg5] using c1933
  have unit192 : (z 192 = true) := by
    simpa [neg3, unit244, neg2] using c1981
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg5, neg0, unit192] using c1880
  have unit191 : (z 191 = true) := by
    simpa [neg0, unit192] using c1876
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg4, unit191, neg3] using c1930
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1917
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, neg3] using c1973
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142] using c2018
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c2067
  have unit196 : (z 196 = true) := by
    simpa [unit144, neg1, neg2] using c2079
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit196] using c2123
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg6, unit196] using c2176
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit146, unit145] using c2168
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg7, unit198, neg8] using c2277
  simpa [unit147, unit146, unit148] using c2217

theorem derive51_2929 (z : ℕ → Bool)
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1872 : (z 191 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    : ¬ (z 138 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 141 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit139 : (z 139 = true) := by
    simpa [neg0, neg2] using c1818
  have unit88 : ¬ (z 88 = true) := by
    simpa [neg3, neg0, neg2] using c1822
  have unit89 : ¬ (z 89 = true) := by
    simpa [neg5, unit139, neg4] using c1872
  have unit90 : (z 90 = true) := by
    simpa [unit89, unit88] using c1859
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit89, unit90, neg4] using c1915
  simpa [unit91, unit90, neg1] using c1960

theorem derive51_2930 (z : ℕ → Bool)
    (c1872 : (z 191 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    : ¬ (z 139 = true) ∨ (z 138 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit89 : ¬ (z 89 = true) := by
    simpa [neg6, neg0, neg4] using c1872
  have unit88 : (z 88 = true) := by
    simpa [neg1, neg0, neg3] using c1820
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit89, unit88] using c1860
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit90, neg5, neg2] using c1965
  simpa [unit90, unit89, unit91] using c1909

theorem derive51_2931 (z : ℕ → Bool)
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2169 : (z 197 = true) ∨ (z 145 = true) ∨ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    : (z 93 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 92 = true) ∨ (z 148 = true) ∨ (z 145 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit94 : ¬ (z 94 = true) := by
    simpa [neg0, neg2] using c2060
  have unit95 : (z 95 = true) := by
    simpa [unit94, neg0] using c2109
  have unit147 : (z 147 = true) := by
    simpa [neg5, neg4, unit95] using c2169
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit94, unit95, neg1] using c2165
  simpa [unit96, neg3, unit147, neg1] using c2221

theorem derive51_2932 (z : ℕ → Bool)
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2766 : ¬ (z 223 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 221 = true))
    (c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true))
    : ¬ (z 169 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit167 : ¬ (z 167 = true) := by
    simpa [neg3, neg0] using c726
  have unit115 : (z 115 = true) := by
    simpa [neg1, neg0, neg4, neg2, neg3, neg5] using c2766
  simpa [neg7, neg6, unit167, unit115] using c627

theorem derive51_2933 (z : ℕ → Bool)
    (c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c2932 : ¬ (z 169 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c828 : (z 119 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c772 : (z 169 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c722 : (z 168 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c666 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 64 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c570 : (z 63 = true) ∨ (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 115 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2640 : ¬ (z 115 = true) ∨ (z 59 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true))
    (c369 : (z 161 = true) ∨ (z 109 = true) ∨ (z 111 = true) ∨ ¬ (z 59 = true))
    : ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 166 = true) ∨ (z 112 = true) ∨ (z 161 = true) ∨ (z 109 = true) ∨ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit171 : (z 171 = true) := by
    simpa [neg8, neg1, neg0] using c886
  have unit172 : (z 172 = true) := by
    simpa [neg7, neg0, neg1] using c937
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg1, unit172] using c881
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg0, neg1, neg2, neg7, neg8, neg9, neg10] using c2932
  have unit167 : (z 167 = true) := by
    simpa [neg2, unit169] using c725
  have unit119 : (z 119 = true) := by
    simpa [unit169, unit170, unit171] using c828
  have unit115 : (z 115 = true) := by
    simpa [neg9, neg3, unit167] using c628
  have unit116 : (z 116 = true) := by
    simpa [neg2, unit167, neg3] using c679
  have unit114 : (z 114 = true) := by
    simpa [unit115, neg3, unit116] using c623
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit167, unit115] using c674
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit119] using c768
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit169, unit117, unit119] using c772
  have unit66 : ¬ (z 66 = true) := by
    simpa [neg2, unit116, unit118] using c722
  have unit65 : (z 65 = true) := by
    simpa [unit66, unit67] using c709
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit66, unit65, unit116] using c666
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit64, unit65] using c610
  have unit113 : (z 113 = true) := by
    simpa [unit63, unit114, unit115] using c570
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg4, unit113] using c468
  have unit59 : (z 59 = true) := by
    simpa [unit115, unit113, neg4, neg9] using c2640
  simpa [neg5, neg6, unit111, unit59] using c369

theorem derive51_2935 (z : ℕ → Bool)
    (c2169 : (z 197 = true) ∨ (z 145 = true) ∨ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    : (z 147 = true) ∨ (z 148 = true) ∨ (z 145 = true) ∨ (z 197 = true) ∨ (z 201 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa [neg3, neg2, neg0] using c2169
  have unit149 : (z 149 = true) := by
    simpa [neg1, neg0] using c2267
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg4, unit149, neg6] using c2372
  have unit98 : (z 98 = true) := by
    simpa [neg1, unit149, neg5] using c2320
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  simpa [unit96, unit95, unit97] using c2209

theorem derive51_2940 (z : ℕ → Bool)
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1346 : (z 309 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    : ¬ (z 281 = true) ∨ ¬ (z 283 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 282 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit230 : (z 230 = true) := by
    simpa [neg2, neg0, neg4] using c1294
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg5, neg0, neg1] using c1346
  have unit229 : (z 229 = true) := by
    simpa [neg3, unit230] using c1234
  simpa [unit231, unit230, neg0, unit229] using c1290

theorem derive51_2941 (z : ℕ → Bool)
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2940 : ¬ (z 281 = true) ∨ ¬ (z 283 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 282 = true) ∨ (z 309 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1340 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c2809 : ¬ (z 233 = true) ∨ ¬ (z 190 = true) ∨ (z 308 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c2803 : ¬ (z 284 = true) ∨ ¬ (z 189 = true) ∨ (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true))
    : ¬ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg12, neg1, neg9] using c1196
  have unit283 : (z 283 = true) := by
    simpa [neg4, neg0] using c1392
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit283, unit280, neg1, neg4, neg12] using c2940
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit231 : (z 231 = true) := by
    simpa [unit281, neg4, unit283] using c1344
  have unit227 : (z 227 = true) := by
    simpa [neg10, neg9, unit279] using c1144
  have unit229 : (z 229 = true) := by
    simpa [neg1, unit279, unit227] using c1190
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit231] using c1284
  have unit232 : (z 232 = true) := by
    simpa [unit231, neg4, unit230] using c1340
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit283, unit231] using c1390
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit233, neg13, neg3, neg6, neg0, neg2, neg5, neg8, neg11, neg12] using c2809
  have unit189 : (z 189 = true) := by
    simpa [unit190, neg7] using c1825
  simpa [neg0, unit189, neg3, unit190, neg6, neg2, neg5, neg13] using c2803

theorem derive51_2942 (z : ℕ → Bool)
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c2771 : (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    : ¬ (z 230 = true) ∨ ¬ (z 279 = true) ∨ (z 283 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg8, neg3, neg5] using c1196
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, neg1] using c1242
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg8, unit281, neg2] using c1343
  have unit227 : (z 227 = true) := by
    simpa [neg6, neg5, neg1] using c1144
  have unit229 : (z 229 = true) := by
    simpa [neg3, neg1, unit227] using c1190
  have unit226 : (z 226 = true) := by
    simpa [unit227, neg5, neg3] using c1139
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit280, neg3, neg0] using c1238
  have unit179 : (z 179 = true) := by
    simpa [unit231, neg0, unit229] using c1287
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c1226
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c1175
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit227] using c1132
  have unit225 : (z 225 = true) := by
    simpa [unit175, unit226, unit227] using c1086
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c1076
  simpa [unit174, neg4, neg2, unit225, neg5, neg6, neg7, neg8] using c2771

theorem derive51_2947 (z : ℕ → Bool)
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 223 = true) ∨ (z 221 = true) ∨ (z 274 = true) ∨ (z 224 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg0, neg1] using c1026
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg0] using c975
  have unit222 : (z 222 = true) := by
    simpa [neg4, neg5, unit172] using c935
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit173, unit172, neg2] using c932
  simpa [unit171, neg3, unit222, neg2] using c886

theorem derive51_2955 (z : ℕ → Bool)
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg0, neg2] using c1934
  simpa [unit244, neg0, neg1] using c1983

theorem derive51_2958 (z : ℕ → Bool)
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2248 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 299 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2194 : (z 248 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    : ¬ (z 300 = true) ∨ ¬ (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 299 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, neg3] using c98
  have unit301 : (z 301 = true) := by
    simpa [neg0, neg3, neg4] using c2248
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit307, neg1, neg0] using c2296
  have unit248 : (z 248 = true) := by
    simpa [neg5, neg4, neg0] using c2194
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit249 : (z 249 = true) := by
    simpa [unit248, neg1] using c2234
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg5, neg6, unit248] using c2138
  have unit247 : (z 247 = true) := by
    simpa [neg6, unit248] using c2134
  have unit251 : (z 251 = true) := by
    simpa [neg1, unit301, unit249] using c2290
  have unit195 : (z 195 = true) := by
    simpa [neg7, neg6, unit247] using c2086
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c2126
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c2175
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit249] using c2231
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c2276
  have unit252 : (z 252 = true) := by
    simpa [unit200, unit251, neg1] using c2337
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c2325
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit303, unit201, unit251] using c2388
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit252] using c2381
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c2434
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c2426
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c2483
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  simpa [unit255, unit204, unit307, neg2, unit201] using c2698

theorem derive51_2965 (z : ℕ → Bool)
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c2730 : ¬ (z 104 = true) ∨ ¬ (z 159 = true) ∨ (z 103 = true) ∨ ¬ (z 155 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    : ¬ (z 204 = true) ∨ (z 153 = true) ∨ ¬ (z 203 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit262 : (z 262 = true) := by
    simpa [neg3, neg4] using c291
  have unit155 : (z 155 = true) := by
    simpa [neg7, neg9, neg0] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg11, neg7] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, neg8, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, neg6, unit156] using c182
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg4, unit158, neg6] using c238
  have unit159 : (z 159 = true) := by
    simpa [unit158, neg5, unit157] using c232
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, neg5] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, neg3, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit152 : (z 152 = true) := by
    simpa [neg10, neg2, neg0] using c2478
  have unit103 : ¬ (z 103 = true) := by
    simpa [neg1, unit152] using c2518
  have unit104 : (z 104 = true) := by
    simpa [unit103, neg1] using c13
  have unit161 : (z 161 = true) := by
    simpa [unit104, unit159, unit103, unit155, unit158] using c2730
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit211, unit161] using c385
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c326
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit211, unit159, unit161] using c330
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit210, unit158, unit160] using c280
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit212, unit160] using c382
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit213, unit161] using c432
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit215, unit113, unit163] using c530
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg12] using c634
  simpa [unit165, unit215, unit216, unit217] using c586

theorem derive51_2966 (z : ℕ → Bool)
    (c2965 : ¬ (z 204 = true) ∨ (z 153 = true) ∨ ¬ (z 203 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 218 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    : (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 218 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg2] using c2965
  simpa [unit204, neg1, neg7] using c2526

theorem derive51_2967 (z : ℕ → Bool)
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2966 : (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 218 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 203 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit154 : (z 154 = true) := by
    simpa [neg7, neg6, neg9] using c32
  have unit153 : ¬ (z 153 = true) := by
    simpa [neg7, neg0, unit154] using c2530
  simpa [unit153, neg0, neg10, neg1, neg2, neg3, neg4, unit154, neg5, neg6, neg8, neg9] using c2966

theorem derive51_2968 (z : ℕ → Bool)
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c479 : (z 112 = true) ∨ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true))
    (c532 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 163 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    : (z 103 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 210 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 218 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit212 : (z 212 = true) := by
    simpa [neg3, neg5] using c333
  have unit104 : ¬ (z 104 = true) := by
    simpa [neg0, neg8] using c14
  have unit105 : (z 105 = true) := by
    simpa [unit104, neg0] using c65
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, neg7] using c123
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg5, unit108, neg6] using c280
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, neg4] using c273
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, neg4] using c326
  have unit162 : (z 162 = true) := by
    simpa [unit160, neg4] using c2859
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, neg3, unit212] using c386
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, unit162, unit212] using c438
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, neg1, neg2] using c494
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit161, unit111] using c427
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg10, unit215, neg2] using c546
  have unit164 : (z 164 = true) := by
    simpa [unit112, unit163, unit162] using c479
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit215, unit163] using c532
  have unit216 : (z 216 = true) := by
    simpa [unit266, unit214, unit164] using c535
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit267, unit165, unit215] using c588
  simpa [unit217, unit216, neg9] using c634

theorem derive51_2969 (z : ℕ → Bool)
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c371 : (z 59 = true) ∨ (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true))
    (c310 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c515 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 63 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c519 : (z 164 = true) ∨ (z 112 = true) ∨ (z 114 = true) ∨ ¬ (z 62 = true))
    (c560 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true))
    (c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c621 : (z 64 = true) ∨ (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c665 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 66 = true))
    (c672 : (z 167 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c819 : (z 170 = true) ∨ (z 118 = true) ∨ (z 120 = true) ∨ ¬ (z 68 = true))
    (c815 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 69 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c860 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c909 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c965 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 72 = true))
    (c1010 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c1059 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c2319 : (z 200 = true) ∨ (z 148 = true) ∨ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c927 : (z 223 = true) ∨ (z 171 = true) ∨ (z 173 = true) ∨ ¬ (z 121 = true))
    (c2270 : (z 97 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2120 : (z 94 = true) ∨ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2070 : (z 93 = true) ∨ (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1115 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 75 = true))
    (c1122 : (z 176 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1160 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1920 : (z 90 = true) ∨ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1209 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c1228 : (z 127 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1265 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 78 = true))
    (c1269 : (z 179 = true) ∨ (z 127 = true) ∨ (z 129 = true) ∨ ¬ (z 77 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1321 : (z 78 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c1310 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1374 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true))
    (c1359 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1415 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 81 = true))
    (c1424 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 130 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1727 : (z 239 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 137 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1471 : (z 81 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1572 : (z 185 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    : (z 112 = true) ∨ (z 111 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 248 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ (z 160 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ (z 202 = true) ∨ (z 251 = true) ∨ ¬ (z 218 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg4, neg20] using c634
  have unit201 : (z 201 = true) := by
    simpa [neg18, neg17] using c2425
  have unit110 : (z 110 = true) := by
    simpa [neg1, neg0] using c417
  have unit113 : (z 113 = true) := by
    simpa [neg0, neg1] using c467
  have unit58 : ¬ (z 58 = true) := by
    simpa [neg11, neg12, unit110] using c322
  have unit59 : (z 59 = true) := by
    simpa [neg1, unit110, neg10] using c371
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit58, unit59] using c310
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, unit59, unit110] using c365
  have unit56 : (z 56 = true) := by
    simpa [unit57, unit58] using c259
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit60, unit59] using c410
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit57, unit56, neg13] using c216
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit60] using c459
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit61, unit62, unit113] using c515
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit55, unit56] using c160
  have unit114 : (z 114 = true) := by
    simpa [neg3, neg0, unit62] using c519
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit63, unit62] using c560
  have unit53 : (z 53 = true) := by
    simpa [unit54, unit55] using c109
  have unit166 : (z 166 = true) := by
    simpa [unit216, neg3, unit114] using c577
  have unit115 : (z 115 = true) := by
    simpa [unit63, unit114, unit113] using c571
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c609
  have unit116 : (z 116 = true) := by
    simpa [unit64, unit115, unit114] using c621
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit54, unit53, neg15] using c64
  have unit167 : ¬ (z 167 = true) := by
    simpa [neg4, unit115, neg5] using c630
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit116] using c665
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit167, unit65, unit115] using c672
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c710
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit52, unit53] using c6
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, neg4, neg20] using c686
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c759
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit52] using c2509
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, neg20] using c734
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit118, unit168, unit169] using c778
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit120 : (z 120 = true) := by
    simpa [unit170, unit118, unit68] using c819
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit119] using c815
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, neg14] using c2466
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg17, unit101, neg16] using c2472
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, neg9, neg2] using c794
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit121 : (z 121 = true) := by
    simpa [unit69, unit120, unit119] using c871
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c860
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c909
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2410
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, neg14] using c2418
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg2] using c842
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit170, unit220, unit221] using c836
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit122] using c965
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c1010
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2359
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit150, neg18, unit201] using c2379
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c1059
  have unit148 : (z 148 = true) := by
    simpa [unit200, unit150, unit98] using c2319
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit173 : (z 173 = true) := by
    simpa [unit223, unit171, unit121] using c927
  have unit147 : (z 147 = true) := by
    simpa [unit97, unit148, unit149] using c2270
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit199, neg19, neg23] using c2287
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c2209
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg22, unit224, unit274] using c996
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit225 : (z 225 = true) := by
    simpa [unit275, unit223, unit173] using c985
  have unit197 : (z 197 = true) := by
    simpa [unit249, unit199, unit147] using c2227
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit198, unit148] using c2223
  have unit247 : (z 247 = true) := by
    simpa [neg6, unit249] using c2183
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit276, unit174, unit224] using c1038
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit174, unit122] using c1024
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit197, unit147] using c2173
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg6, unit146, unit198] using c2180
  have unit144 : (z 144 = true) := by
    simpa [unit94, unit145, unit146] using c2120
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit226, unit124, unit174] using c1080
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, neg6, unit247] using c2137
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit143 : (z 143 = true) := by
    simpa [unit93, unit144, unit145] using c2070
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit125] using c1115
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit176, unit74, unit124] using c1122
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, unit143] using c2027
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit177, unit227, unit228] using c1186
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c1160
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c1168
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, neg8, neg7] using c2045
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg21, unit244, neg7] using c1996
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit140 : (z 140 = true) := by
    simpa [unit90, unit141, unit142] using c1920
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c1209
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit127, unit177, unit178] using c1228
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit230, unit128, unit178] using c1280
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit140, unit192] using c1880
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit128] using c1265
  have unit129 : (z 129 = true) := by
    simpa [unit179, unit127, unit77] using c1269
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit180, unit230, unit231] using c1336
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit241, unit139, unit191] using c1830
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit130 : (z 130 = true) := by
    simpa [unit78, unit129, unit128] using c1321
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1310
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit181, unit129] using c1374
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, unit241, unit240] using c1787
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit87, unit86, unit137] using c1716
  have unit182 : (z 182 = true) := by
    simpa [unit232, unit180, unit130] using c1377
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1359
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit131] using c1415
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit182, unit130] using c1424
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit188, unit138] using c1723
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit187 : (z 187 = true) := by
    simpa [unit239, unit189, unit137] using c1727
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit133 : (z 133 = true) := by
    simpa [unit81, unit132, unit131] using c1471
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit238, unit136, unit188] using c1680
  have unit185 : (z 185 = true) := by
    simpa [unit83, unit133, unit135] using c1572
  simpa [unit186, unit185, unit187] using c1626

theorem derive51_2970 (z : ℕ → Bool)
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2272 : (z 199 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2321 : (z 98 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2465 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 102 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    : ¬ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 153 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg3, neg0] using c2368
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg4, neg2, neg0] using c2272
  have unit98 : (z 98 = true) := by
    simpa [neg3, neg0, neg1] using c2321
  have unit101 : (z 101 = true) := by
    simpa [unit151, neg7, neg9] using c2470
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit97, unit98, neg0] using c2315
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit99, unit97] using c2629
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit100, unit101, neg7] using c2465
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, neg8] using c63
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, neg6] using c215
  simpa [unit57, unit56, neg5] using c260

theorem derive51_2971 (z : ℕ → Bool)
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2178 : (z 146 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2970 : ¬ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 153 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c1969 : (z 193 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 91 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true))
    (c721 : (z 66 = true) ∨ (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c1920 : (z 90 = true) ∨ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c971 : (z 71 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1021 : (z 72 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1672 : (z 187 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1077 : (z 226 = true) ∨ (z 174 = true) ∨ (z 176 = true) ∨ ¬ (z 124 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : (z 195 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true) ∨ (z 150 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 199 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit147 : (z 147 = true) := by
    simpa [neg8, neg2, neg1] using c2229
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg15, neg27] using c634
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg0, neg6, neg7] using c2086
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, neg7, neg1] using c2131
  have unit194 : (z 194 = true) := by
    simpa [neg0, unit196] using c2075
  have unit244 : (z 244 = true) := by
    simpa [neg6, unit246] using c2033
  have unit146 : (z 146 = true) := by
    simpa [unit196, neg1, neg2] using c2178
  have unit145 : (z 145 = true) := by
    simpa [unit146, neg1, unit147] using c2173
  have unit148 : (z 148 = true) := by
    simpa [unit147, neg2, unit146] using c2224
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147, neg3, neg8, neg11, neg20, neg22, neg23, neg25] using c2970
  have unit151 : (z 151 = true) := by
    simpa [neg3, unit149] using c2367
  have unit97 : (z 97 = true) := by
    simpa [unit149, unit148, unit147] using c2271
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg26, unit151, neg25] using c2472
  have unit100 : (z 100 = true) := by
    simpa [neg3, unit151, neg22] using c2420
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit151] using c2416
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, neg24, neg21] using c2676
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2360
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, neg19, neg11] using c265
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, neg11, neg18] using c315
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, neg11] using c360
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, neg9, neg12] using c465
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit196, unit94, unit146] using c2122
  have unit114 : (z 114 = true) := by
    simpa [unit62, neg10, neg12] using c521
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, neg9] using c510
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit166 : (z 166 = true) := by
    simpa [unit216, neg14, unit114] using c577
  have unit115 : (z 115 = true) := by
    simpa [unit63, unit114, neg10] using c571
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit143, neg0, unit194] using c2029
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit167 : ¬ (z 167 = true) := by
    simpa [neg15, unit115, neg16] using c630
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit166, unit114] using c624
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit141 : (z 141 = true) := by
    simpa [unit193, unit143, unit91] using c1969
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, neg6, unit244] using c1987
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, neg15, neg27] using c686
  have unit117 : (z 117 = true) := by
    simpa [unit65, unit116, unit115] using c671
  have unit118 : (z 118 = true) := by
    simpa [unit66, unit117, unit116] using c721
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit140 : (z 140 = true) := by
    simpa [unit90, unit141, unit142] using c1920
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, neg27] using c734
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit190 : (z 190 = true) := by
    simpa [unit242, unit192, unit140] using c1877
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, neg5, neg4] using c1895
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, neg17, neg13] using c794
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit240 : (z 240 = true) := by
    simpa [unit292, unit242, unit190] using c1835
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, neg4] using c1842
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg13] using c842
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit121] using c915
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c960
  have unit123 : (z 123 = true) := by
    simpa [unit71, unit122, unit121] using c971
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit188, unit138] using c1723
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1709
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit124 : (z 124 = true) := by
    simpa [unit72, unit123, unit122] using c1021
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit238, unit136, unit188] using c1680
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit187, unit85, unit137] using c1672
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, unit224, unit225] using c1036
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit176 : (z 176 = true) := by
    simpa [unit226, unit174, unit124] using c1077
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit186, unit238, unit237] using c1637
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1618
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c1567
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit226, unit176] using c1135
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c1584
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit177, unit227, unit228] using c1186
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit235, unit133, unit185] using c1530
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit229, unit279, unit280] using c1244
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, unit235, unit234] using c1487
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  have unit283 : (z 283 = true) := by
    simpa [unit282, unit281] using c1341
  simpa [unit233, unit285, unit284, unit283] using c1445

theorem derive51_2972 (z : ℕ → Bool)
    (c2229 : (z 147 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c2971 : (z 195 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true) ∨ (z 150 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 199 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 218 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    : ¬ (z 197 = true) ∨ ¬ (z 198 = true) ∨ (z 150 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 199 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 271 = true) ∨ (z 164 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 248 = true) ∨ (z 270 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit147 : (z 147 = true) := by
    simpa [neg7, neg1, neg0] using c2229
  have unit195 : (z 195 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27] using c2971
  have unit196 : (z 196 = true) := by
    simpa [unit195, neg0] using c2126
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg16, unit196, neg1] using c2180
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit146, unit147, neg1] using c2223
  have unit149 : (z 149 = true) := by
    simpa [unit148, neg2] using c2317
  simpa [unit148, unit147, unit149] using c2268

theorem derive51_2973 (z : ℕ → Bool)
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c2700 : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true))
    : ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit190 : (z 190 = true) := by
    simpa [neg3, neg2, neg0] using c1837
  have unit189 : (z 189 = true) := by
    simpa [neg1, neg0, neg2] using c1786
  simpa [unit190, unit189, neg2, neg3, neg4, neg5, neg6] using c2700

theorem derive51_2974 (z : ℕ → Bool)
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true))
    (c780 : (z 220 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c728 : (z 117 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true))
    : (z 223 = true) ∨ (z 224 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit222 : (z 222 = true) := by
    simpa [neg0, neg1] using c933
  have unit171 : (z 171 = true) := by
    simpa [neg0, unit222, neg2] using c887
  have unit170 : (z 170 = true) := by
    simpa [neg3, neg2, unit222] using c836
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg2, unit171] using c831
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg3, neg4, unit170] using c780
  have unit117 : (z 117 = true) := by
    simpa [neg5, neg4, unit169] using c728
  simpa [unit118, unit117, neg4, neg6] using c724

theorem derive51_2975 (z : ℕ → Bool)
    (c2974 : (z 223 = true) ∨ (z 224 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    : (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit223 : (z 223 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5, neg6] using c2974
  have unit222 : (z 222 = true) := by
    simpa [neg2, unit223] using c884
  simpa [neg0, unit223, neg1, unit222] using c940

theorem derive51_2976 (z : ℕ → Bool)
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit222 : (z 222 = true) := by
    simpa [neg2, neg0] using c884
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg1, neg2, neg0] using c888
  have unit170 : (z 170 = true) := by
    simpa [neg3, neg2, unit222] using c836
  have unit169 : (z 169 = true) := by
    simpa [neg4, unit170] using c776
  simpa [unit171, unit170, neg2, unit169] using c832

theorem derive51_2978 (z : ℕ → Bool)
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    : ¬ (z 138 = true) ∨ (z 137 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg1, neg0, neg3] using c1773
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, neg0] using c1818
  simpa [unit140, unit139, neg2] using c1867

theorem derive51_2979 (z : ℕ → Bool)
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c2978 : ¬ (z 138 = true) ∨ (z 137 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 187 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg4, neg0, neg2] using c1730
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, neg1, neg2] using c2978
  have unit188 : (z 188 = true) := by
    simpa [neg0, neg2] using c1726
  simpa [unit138, neg3, neg2, unit188] using c1779

theorem derive51_2980 (z : ℕ → Bool)
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1295 : (z 230 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 280 = true) ∨ (z 279 = true) ∨ ¬ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg0, neg1] using c1526
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg7, neg6] using c1537
  have unit182 : (z 182 = true) := by
    simpa [unit183, neg0] using c1475
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, neg6] using c1484
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit233, neg5, neg4] using c1445
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, neg4] using c1392
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit281, neg2] using c1295
  have unit229 : (z 229 = true) := by
    simpa [neg3, neg2, unit281] using c1244
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit281, unit229] using c1290
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit282, unit230, unit232] using c1338
  have unit181 : (z 181 = true) := by
    simpa [unit233, unit232, unit231] using c1387
  simpa [unit180, unit181, unit232, unit182] using c1381

theorem derive51_2981 (z : ℕ → Bool)
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1728 : (z 137 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c2980 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 280 = true) ∨ (z 279 = true) ∨ ¬ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1295 : (z 230 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 188 = true) ∨ ¬ (z 280 = true) ∨ (z 279 = true) ∨ (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit284 : (z 284 = true) := by
    simpa [neg3, neg4] using c1491
  have unit138 : (z 138 = true) := by
    simpa [neg9, neg8, neg0] using c1779
  have unit137 : (z 137 = true) := by
    simpa [neg7, neg0, neg8] using c1728
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg7, neg0] using c1676
  have unit136 : (z 136 = true) := by
    simpa [unit137, neg0, unit138] using c1723
  have unit185 : (z 185 = true) := by
    simpa [unit186, neg7] using c1625
  have unit184 : (z 184 = true) := by
    simpa [unit185, neg1, neg2, unit284, neg3, neg5, neg6] using c2980
  have unit234 : (z 234 = true) := by
    simpa [neg4, neg6, unit184] using c1535
  have unit183 : (z 183 = true) := by
    simpa [unit184, neg5, unit185] using c1531
  have unit134 : (z 134 = true) := by
    simpa [unit186, unit185, unit184] using c1579
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg3, unit183, neg5] using c1488
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit234, unit184] using c1481
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit136] using c1618
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit233, neg3, unit284] using c1445
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c1434
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit184, unit134] using c1523
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit281, neg1] using c1295
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit183, unit133] using c1473
  have unit180 : (z 180 = true) := by
    simpa [unit232, unit231, unit230] using c1337
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit182, unit132] using c1423
  simpa [unit232, unit130, unit180, unit182] using c1380

theorem derive51_2982 (z : ℕ → Bool)
    (c1184 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1188 : (z 279 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    : ¬ (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit228 : (z 228 = true) := by
    simpa [neg2, neg0] using c1184
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg1, neg2, neg0] using c1188
  have unit176 : (z 176 = true) := by
    simpa [neg3, neg2, unit228] using c1136
  simpa [unit177, unit176, neg2, neg4] using c1132

theorem derive51_2983 (z : ℕ → Bool)
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    : ¬ (z 233 = true) ∨ ¬ (z 186 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg3] using c1484
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg2, neg0, neg3] using c1488
  have unit184 : (z 184 = true) := by
    simpa [neg4, neg3, unit234] using c1537
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, neg3] using c1531
  simpa [unit185, unit184, neg1] using c1576

theorem derive51_2984 (z : ℕ → Bool)
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c728 : (z 117 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c670 : (z 65 = true) ∨ (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 117 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c666 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 64 = true))
    (c716 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 65 = true))
    (c766 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 66 = true))
    (c822 : (z 170 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c928 : (z 121 = true) ∨ (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2981 : ¬ (z 188 = true) ∨ ¬ (z 280 = true) ∨ (z 279 = true) ∨ (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c2982 : ¬ (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ ¬ (z 175 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2983 : ¬ (z 233 = true) ∨ ¬ (z 186 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    : (z 171 = true) ∨ (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ ¬ (z 277 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit284 : (z 284 = true) := by
    simpa [neg1, neg2] using c1491
  have unit169 : (z 169 = true) := by
    simpa [neg9, neg0] using c825
  have unit172 : (z 172 = true) := by
    simpa [neg0, neg9] using c875
  have unit117 : (z 117 = true) := by
    simpa [neg14, neg13, unit169] using c728
  have unit118 : (z 118 = true) := by
    simpa [neg9, unit169, neg13] using c779
  have unit65 : (z 65 = true) := by
    simpa [neg16, neg15, unit117] using c670
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit64 : (z 64 = true) := by
    simpa [neg17, unit65] using c610
  have unit66 : (z 66 = true) := by
    simpa [unit65, neg15, unit64] using c666
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit117, unit65] using c716
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit118, unit66] using c766
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg9, unit68, unit118] using c822
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit121, neg0, unit172] using c928
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit173, neg10, neg12] using c986
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, neg12] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, neg11, neg8] using c1094
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg18, unit227, neg8] using c1146
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit280, unit279, neg1, neg2, neg3, neg4, neg5, neg6, neg7] using c2981
  have unit186 : (z 186 = true) := by
    simpa [neg5, unit188] using c1675
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit279, unit227, unit226, unit175] using c2982
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit229, unit279, unit280] using c1244
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit186, neg1, neg3, neg4] using c2983
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  have unit283 : (z 283 = true) := by
    simpa [unit282, unit281] using c1341
  simpa [unit233, neg1, unit284, unit283] using c1445

theorem derive51_2985 (z : ℕ → Bool)
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2983 : ¬ (z 233 = true) ∨ ¬ (z 186 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg2] using c1484
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg1, neg0, neg2] using c1488
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2983
  have unit184 : (z 184 = true) := by
    simpa [neg3, neg2, unit234] using c1537
  have unit185 : (z 185 = true) := by
    simpa [unit186, neg4] using c1625
  simpa [unit183, unit184, neg2, unit185] using c1531

theorem derive51_2988 (z : ℕ → Bool)
    (c1871 : (z 89 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    : ¬ (z 140 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true) ∨ (z 141 = true) ∨ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit89 : (z 89 = true) := by
    simpa [neg5, neg0, neg2] using c1871
  have unit88 : ¬ (z 88 = true) := by
    simpa [neg6, neg4, neg0] using c1822
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  simpa [unit87, unit86, neg3, neg1] using c1716

theorem derive51_2989 (z : ℕ → Bool)
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg3, neg4, neg0] using c1038
  have unit225 : (z 225 = true) := by
    simpa [neg4, neg0] using c1034
  have unit173 : (z 173 = true) := by
    simpa [neg2, neg4, unit225] using c986
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, neg4] using c982
  simpa [unit172, neg1, unit173] using c926

theorem derive51_2990 (z : ℕ → Bool)
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c878 : (z 120 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true))
    : ¬ (z 225 = true) ∨ (z 226 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit173 : (z 173 = true) := by
    simpa [neg5, neg6, neg0] using c986
  have unit174 : (z 174 = true) := by
    simpa [neg1, neg0, neg6] using c1037
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg5, neg3, unit173] using c930
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg6, unit174] using c981
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit121, neg3, neg2] using c874
  simpa [unit120, neg4, neg3, unit172] using c878

theorem derive51_2991 (z : ℕ → Bool)
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c2979 : ¬ (z 187 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 239 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2984 : (z 171 = true) ∨ (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 189 = true) ∨ (z 190 = true) ∨ ¬ (z 277 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 308 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c2985 : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2989 : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c2990 : ¬ (z 225 = true) ∨ (z 226 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ (z 170 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c2982 : ¬ (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ ¬ (z 175 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 189 = true) ∨ (z 190 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 287 = true) ∨ (z 288 = true) ∨ (z 239 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit277 : (z 277 = true) := by
    simpa [neg11, neg9] using c1041
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg1, neg0] using c1826
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg6, unit191, neg7] using c1927
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit141, neg0, neg1, neg5] using c2979
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, neg5, neg2] using c1687
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, neg2] using c1634
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, neg4, neg3] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg19, unit235, neg3] using c1546
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit171 : (z 171 = true) := by
    simpa [unit285, unit286, unit235, unit236, unit187, neg0, neg1, unit277, neg8, neg10, neg11, neg12, neg14, neg15, neg16, neg17, neg18, neg20] using c2984
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg8, unit171] using c826
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg13, neg15, unit169] using c727
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, neg16] using c718
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit235, unit236, unit187] using c2985
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit233, unit285, unit284] using c1445
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit171, neg10, neg11, neg12] using c2989
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, neg11, unit277] using c1094
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit280, unit281] using c1244
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit226] using c2612
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit119, unit171, neg8, neg10, neg12] using c2990
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg9, neg10, unit225] using c985
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit229, unit279, unit227, unit226] using c2982
  have unit176 : (z 176 = true) := by
    simpa [unit226, unit227, unit228] using c1136
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit175] using c1025
  simpa [unit175, unit174, unit176] using c1076

theorem derive51_2992 (z : ℕ → Bool)
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1972 : (z 193 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c2931 : (z 93 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 92 = true) ∨ (z 148 = true) ∨ (z 145 = true) ∨ (z 197 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    : ¬ (z 141 = true) ∨ (z 193 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg2, neg3] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, neg2] using c2067
  have unit91 : ¬ (z 91 = true) := by
    simpa [neg1, neg0, unit143] using c1972
  have unit142 : (z 142 = true) := by
    simpa [neg0, unit143] using c1968
  have unit92 : (z 92 = true) := by
    simpa [unit144, unit143, unit142] using c2021
  have unit93 : (z 93 = true) := by
    simpa [neg3, unit92, neg4, neg2, neg5] using c2931
  simpa [unit91, unit92, unit143, unit93] using c2015

theorem derive51_2993 (z : ℕ → Bool)
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1895 : (z 242 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c2992 : ¬ (z 141 = true) ∨ (z 193 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2991 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 287 = true) ∨ (z 288 = true) ∨ (z 239 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : (z 145 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit195 : (z 195 = true) := by
    simpa [neg18, neg19] using c2125
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg0, neg12] using c2118
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, neg18, unit195] using c2079
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, neg17, neg16] using c1987
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg15, unit192, neg16] using c1938
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, neg15, neg14] using c1895
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, neg14] using c1842
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit193, neg0, neg12, neg13, neg19] using c2992
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, unit193, unit192] using c1929
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg20, unit238, unit290] using c1696
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit189, unit190, unit238, unit288, unit239, unit243, unit193, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg20, neg21] using c2991
  simpa [unit288, unit287, unit289] using c1641

theorem derive51_2994 (z : ℕ → Bool)
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2991 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 287 = true) ∨ (z 288 = true) ∨ (z 239 = true) ∨ (z 243 = true) ∨ (z 193 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : (z 191 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit241 : (z 241 = true) := by
    simpa [neg3, neg4] using c1883
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg0, neg5] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, neg0] using c1825
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, neg3, unit241] using c1837
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg2, unit189, unit241] using c1788
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, neg2, neg1] using c1745
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg18, unit238, neg1] using c1696
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit189, unit190, unit238, unit288, unit239, neg4, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c2991
  simpa [unit288, unit287, unit289] using c1641

theorem derive51_2995 (z : ℕ → Bool)
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c2982 : ¬ (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ ¬ (z 175 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit277 : (z 277 = true) := by
    simpa [neg4, neg2] using c1041
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg0, neg5] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, neg0] using c1083
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg2, neg3, neg0] using c985
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, neg4, unit277] using c1094
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg6, unit227, unit277] using c1146
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit280, neg1] using c1244
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit226] using c2612
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit229, unit279, unit227, unit226] using c2982
  have unit176 : (z 176 = true) := by
    simpa [unit226, unit227, unit228] using c1136
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit175] using c1025
  simpa [unit175, unit174, unit176] using c1076

theorem derive51_2996 (z : ℕ → Bool)
    (c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1671 : (z 85 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1665 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 86 = true))
    : ¬ (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 136 = true) ∨ (z 137 = true) ∨ ¬ (z 87 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit84 : ¬ (z 84 = true) := by
    simpa [neg1, neg0, neg2] using c1622
  have unit135 : (z 135 = true) := by
    simpa [neg0, neg2] using c1618
  have unit85 : (z 85 = true) := by
    simpa [neg3, neg2, unit135] using c1671
  have unit86 : (z 86 = true) := by
    simpa [unit85, neg4] using c1710
  simpa [unit84, unit85, neg2, unit86] using c1665

theorem derive51_2997 (z : ℕ → Bool)
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2980 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 280 = true) ∨ (z 279 = true) ∨ ¬ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true))
    : (z 278 = true) ∨ (z 184 = true) ∨ ¬ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ ¬ (z 277 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg0, neg7] using c1142
  have unit280 : (z 280 = true) := by
    simpa [unit279, neg0] using c1191
  simpa [neg1, neg5, unit280, unit279, neg2, neg3, neg4, neg6] using c2980

theorem derive51_2998 (z : ℕ → Bool)
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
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
    (c2994 : (z 191 = true) ∨ ¬ (z 290 = true) ∨ (z 291 = true) ∨ (z 242 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1971 : (z 91 = true) ∨ (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 141 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1815 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 89 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1772 : (z 189 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2985 : ¬ (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ (z 236 = true) ∨ (z 187 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2995 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 308 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c2996 : ¬ (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 136 = true) ∨ (z 137 = true) ∨ ¬ (z 87 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c2997 : (z 278 = true) ∨ (z 184 = true) ∨ ¬ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ ¬ (z 277 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2989 : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    : ¬ (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit277 : (z 277 = true) := by
    simpa [neg6, neg4] using c1041
  have unit93 : (z 93 = true) := by
    simpa [neg0, neg2, neg1] using c2115
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg20, neg0, neg14] using c2122
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, neg20, neg19] using c2079
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, neg2] using c2068
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, neg19] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, neg18, neg17] using c1987
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg16, unit192, neg17] using c1938
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit242, neg16, neg15] using c1895
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, neg15] using c1842
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit191 : (z 191 = true) := by
    simpa [unit290, unit291, unit242, unit243, unit192, unit193, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg21, neg22] using c2994
  have unit141 : (z 141 = true) := by
    simpa [unit193, unit192, unit191] using c1929
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit91 : (z 91 = true) := by
    simpa [unit143, unit142, unit141] using c1971
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit140, unit192] using c1880
  have unit92 : (z 92 = true) := by
    simpa [unit91, unit93] using c2010
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit142, unit92] using c1965
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit141, unit91] using c1915
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit140, unit90] using c1865
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg21, unit238, unit290] using c1696
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit139, unit89] using c1815
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit190, unit88, unit140] using c1822
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit189, unit87, unit139] using c1772
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit137, unit189, unit188] using c1729
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg21, unit235, unit287] using c1546
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit235, unit236, unit187] using c2985
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit233, unit285, unit284] using c1445
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit225 : (z 225 = true) := by
    simpa [unit281, neg4, neg5, neg6, neg7, neg22] using c2995
  have unit173 : (z 173 = true) := by
    simpa [neg5, neg7, unit225] using c986
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit186, unit136, unit137, unit87] using c2996
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit134, unit186, unit185] using c1579
  have unit278 : (z 278 = true) := by
    simpa [unit184, unit284, unit285, unit235, unit185, unit236, unit277] using c2997
  have unit226 : (z 226 = true) := by
    simpa [neg6, unit277, unit278] using c1094
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg6, neg7, unit226] using c1038
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit226, neg5, neg6, neg7] using c2989
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, neg7] using c982
  simpa [unit171, neg3, unit172] using c875

theorem derive51_2999 (z : ℕ → Bool)
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c516 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 61 = true))
    (c522 : (z 164 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c738 : (z 270 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2975 : (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c2993 : (z 145 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2998 : ¬ (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ (z 170 = true) ∨ (z 275 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true) ∨ (z 219 = true) ∨ ¬ (z 168 = true) ∨ (z 167 = true) ∨ ¬ (z 116 = true) ∨ (z 115 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    : ¬ (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 112 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit146 : (z 146 = true) := by
    simpa [neg9, neg4] using c2217
  have unit195 : (z 195 = true) := by
    simpa [neg10, neg11] using c2125
  have unit63 : (z 63 = true) := by
    simpa [neg0, neg2, neg1] using c516
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg16, neg0, neg20] using c522
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, neg2] using c568
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, neg16, neg15] using c578
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, neg15] using c626
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, neg14, neg19] using c686
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg13, unit168, neg19] using c738
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, neg13, neg12] using c794
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg12] using c842
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit221, unit220, unit168, unit167, unit116] using c2975
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg18, unit224, unit274] using c996
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c934
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit272, unit220, unit222] using c835
  have unit145 : (z 145 = true) := by
    simpa [unit170, unit275, unit223, unit276, unit224, unit219, unit168, unit167, unit116, unit115, unit63, unit146, neg4, neg5, neg6, neg7, neg8, neg10, neg11, neg17, neg18] using c2993
  have unit95 : (z 95 = true) := by
    simpa [neg9, unit146, unit145] using c2171
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit145, unit170, unit275, unit223, unit276, unit224, unit219, unit168, unit167, unit116, unit115, unit63, unit146, neg5, neg6, neg7, neg8, unit195, neg10, neg17, neg18] using c2998
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit94, unit95, unit146] using c2165
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit96, unit95] using c2210
  simpa [unit97, unit96, neg3] using c2259

theorem derive51_3000 (z : ℕ → Bool)
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    : (z 57 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 103 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit56 : ¬ (z 56 = true) := by
    simpa [neg0, neg3] using c260
  have unit55 : (z 55 = true) := by
    simpa [unit56, neg0] using c209
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit56, unit55, neg2] using c166
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit54, unit55] using c110
  have unit52 : (z 52 = true) := by
    simpa [unit53, unit54] using c57
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit53, unit52, neg4] using c12
  simpa [unit102, neg1, unit52] using c2510

theorem derive51_3001 (z : ℕ → Bool)
    (c522 : (z 164 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c470 : (z 61 = true) ∨ (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 113 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c466 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 60 = true))
    : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg2, neg3, neg0] using c522
  have unit113 : (z 113 = true) := by
    simpa [neg3, neg0] using c518
  have unit61 : (z 61 = true) := by
    simpa [neg4, neg3, unit113] using c470
  have unit60 : (z 60 = true) := by
    simpa [neg1, unit61] using c410
  simpa [unit62, unit61, neg3, unit60] using c466

theorem derive51_3002 (z : ℕ → Bool)
    (c470 : (z 61 = true) ∨ (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 113 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c2999 : ¬ (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 113 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 112 = true))
    : ¬ (z 113 = true) ∨ (z 114 = true) ∨ (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 244 = true) ∨ (z 245 = true) ∨ (z 147 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 271 = true) ∨ (z 270 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit61 : (z 61 = true) := by
    simpa [neg20, neg19, neg0] using c470
  have unit62 : (z 62 = true) := by
    simpa [neg1, neg0, neg19] using c521
  simpa [unit62, unit61, neg0, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c2999

theorem derive51_3003 (z : ℕ → Bool)
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    : (z 96 = true) ∨ ¬ (z 95 = true) ∨ (z 98 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg0, neg1] using c2210
  simpa [unit97, neg0, neg2] using c2259
