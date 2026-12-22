import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_3221 (z : ℕ → Bool)
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c2931 : (z 93 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 92 = true) ∨ (z 148 = true) ∨ (z 145 = true) ∨ (z 197 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c2930 : ¬ (z 139 = true) ∨ (z 138 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true) ∨ (z 191 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true))
    (c3219 : ¬ (z 135 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 137 = true) ∨ (z 138 = true) ∨ (z 187 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3220 : (z 231 = true) ∨ (z 184 = true) ∨ ¬ (z 186 = true) ∨ (z 187 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    : ¬ (z 192 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ (z 145 = true) ∨ ¬ (z 193 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ (z 194 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg7, neg14] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, neg7] using c2067
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg6, neg0] using c1876
  have unit141 : (z 141 = true) := by
    simpa [neg6, neg0, neg8] using c1928
  have unit142 : (z 142 = true) := by
    simpa [neg11, neg8, neg0] using c1979
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg9, unit190] using c3028
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg5, neg9, unit190] using c1777
  have unit140 : (z 140 = true) := by
    simpa [unit141, neg0, unit142] using c1923
  have unit92 : (z 92 = true) := by
    simpa [unit144, unit143, unit142] using c2021
  have unit186 : (z 186 = true) := by
    simpa [unit187, neg9] using c1675
  have unit93 : (z 93 = true) := by
    simpa [neg14, unit92, neg15, neg7, neg16] using c2931
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit92, unit140, unit141, unit142, neg6] using c2930
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit142, unit92] using c1965
  have unit89 : (z 89 = true) := by
    simpa [unit139, unit140, unit141] using c1870
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit140, unit90] using c1865
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit88, unit137, unit138, unit187] using c3219
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit135, unit187, unit186] using c1629
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, neg4, neg3] using c1587
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit233 : (z 233 = true) := by
    simpa [neg1, unit235] using c1483
  have unit231 : (z 231 = true) := by
    simpa [unit184, unit186, unit187, neg1, neg2, neg3, neg4, neg10, neg12, neg13] using c3220
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit233] using c1384
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg10, unit231, unit233] using c1388
  have unit182 : (z 182 = true) := by
    simpa [neg1, unit233, unit232] using c1437
  simpa [unit181, unit182, unit233, unit183] using c1431

theorem derive51_3222 (z : ℕ → Bool)
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c3220 : (z 231 = true) ∨ (z 184 = true) ∨ ¬ (z 186 = true) ∨ (z 187 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    : (z 187 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, neg5, neg4] using c1587
  have unit233 : (z 233 = true) := by
    simpa [neg2, unit235] using c1483
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg6] using c1675
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg1, unit186] using c1576
  have unit231 : (z 231 = true) := by
    simpa [unit184, unit186, neg0, neg2, neg3, neg4, neg5, neg7, neg8, neg9] using c3220
  have unit183 : (z 183 = true) := by
    simpa [unit184, neg1] using c1525
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit233] using c1384
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg7, unit231, unit233] using c1388
  have unit182 : (z 182 = true) := by
    simpa [neg2, unit233, unit232] using c1437
  simpa [unit181, unit182, unit233, unit183] using c1431

theorem derive51_3223 (z : ℕ → Bool)
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    : ¬ (z 231 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 283 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit232 : (z 232 = true) := by
    simpa [neg0, neg2] using c1384
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg4, neg0, neg2] using c1388
  have unit182 : (z 182 = true) := by
    simpa [neg3, neg2, unit232] using c1437
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg1] using c1476
  simpa [unit181, unit182, neg2, unit183] using c1431

theorem derive51_3224 (z : ℕ → Bool)
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    : ¬ (z 182 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ (z 185 = true) ∨ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit183 : (z 183 = true) := by
    simpa [neg0, neg2] using c1476
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg4, neg0, neg2] using c1480
  have unit133 : (z 133 = true) := by
    simpa [neg3, neg2, unit183] using c1529
  simpa [unit132, unit133, neg2, neg1] using c1523

theorem derive51_3225 (z : ℕ → Bool)
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1628 : (z 135 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c3223 : ¬ (z 231 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 283 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c3224 : ¬ (z 182 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ (z 185 = true) ∨ (z 234 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c3217 : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ (z 234 = true) ∨ (z 284 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    : (z 135 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 233 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 238 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit282 : (z 282 = true) := by
    simpa [neg8, neg5] using c1391
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg0, neg3, neg1] using c1628
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg6, unit186, neg7] using c1677
  have unit184 : (z 184 = true) := by
    simpa [neg3, unit186] using c1575
  have unit134 : (z 134 = true) := by
    simpa [neg0, unit136] using c1617
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit184, neg2, neg4, neg8] using c3223
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, neg8, unit282] using c1345
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg9, unit279] using c1142
  have unit226 : (z 226 = true) := by
    simpa [neg10, neg9, unit278] using c1094
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c1134
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit134, unit184, neg3, neg4] using c3224
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, neg4, neg2] using c1437
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit232, unit229, unit228, unit231, unit280, neg4, neg5] using c3217
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit280, unit228, unit230] using c1238
  have unit179 : (z 179 = true) := by
    simpa [unit231, unit230, unit229] using c1287
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c1326
  simpa [unit178, unit179, unit230, unit180] using c1281

theorem derive51_3226 (z : ℕ → Bool)
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c3217 : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ (z 234 = true) ∨ (z 284 = true))
    : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit282 : (z 282 = true) := by
    simpa [neg5, neg4] using c1391
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg0, neg2] using c1384
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, neg5, unit282] using c1345
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg6, unit279] using c1142
  have unit226 : (z 226 = true) := by
    simpa [neg7, neg6, unit278] using c1094
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c1134
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  simpa [neg0, neg1, unit229, unit228, unit231, unit280, neg3, neg4] using c3217

theorem derive51_3227 (z : ℕ → Bool)
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3222 : (z 187 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c3225 : (z 135 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 233 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 238 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c3013 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ (z 138 = true))
    (c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1721 : (z 86 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c3226 : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1522 : (z 184 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1572 : (z 185 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1615 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 85 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    : (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 237 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit236 : (z 236 = true) := by
    simpa [neg4, neg5] using c1633
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg4, unit236] using c1587
  have unit233 : (z 233 = true) := by
    simpa [neg2, unit235] using c1483
  have unit187 : (z 187 = true) := by
    simpa [neg0, neg2, neg3, unit236, neg4, neg8, neg9, neg10, neg11] using c3222
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg8, unit187] using c1726
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg6, unit189, neg7] using c1827
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, neg1] using c1818
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit135 : (z 135 = true) := by
    simpa [unit187, unit233, neg0, neg2, neg3, neg5, neg8, neg9, neg10, neg11] using c3225
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit138] using c3013
  have unit186 : (z 186 = true) := by
    simpa [neg5, neg8, unit136] using c1677
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit86 : (z 86 = true) := by
    simpa [unit138, unit137, unit136] using c1721
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, unit186] using c1576
  have unit183 : (z 183 = true) := by
    simpa [unit184, neg0] using c1525
  have unit232 : (z 232 = true) := by
    simpa [unit183, unit233, neg2, neg3, neg9, neg10, neg11] using c3226
  have unit182 : (z 182 = true) := by
    simpa [neg2, unit233, unit232] using c1437
  have unit132 : (z 132 = true) := by
    simpa [unit184, unit183, unit182] using c1479
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit184, unit132, unit134] using c1522
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit134] using c1518
  have unit83 : ¬ (z 83 = true) := by
    simpa [neg0, unit133, unit135] using c1572
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1559
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit135] using c1615
  simpa [unit85, unit84, unit86] using c1660

theorem derive51_3229 (z : ℕ → Bool)
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    : (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit187 : (z 187 = true) := by
    simpa [neg0, neg1, neg2] using c1629
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg6, unit187] using c1726
  have unit136 : (z 136 = true) := by
    simpa [neg6, unit187, neg1] using c1679
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg4, unit189, neg5] using c1827
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, unit136, unit187] using c1673
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, neg3] using c1818
  simpa [unit138, unit137, unit139] using c1767

theorem derive51_3230 (z : ℕ → Bool)
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c3221 : ¬ (z 192 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ (z 145 = true) ∨ ¬ (z 193 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ (z 194 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c3227 : (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 237 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c3229 : (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1778 : (z 138 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c2978 : ¬ (z 138 = true) ∨ (z 137 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true))
    (c1871 : (z 89 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1672 : (z 187 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1765 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 88 = true))
    : ¬ (z 193 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg7, neg8] using c1934
  have unit308 : (z 308 = true) := by
    simpa [neg15] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg15, unit308] using c46
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg6, neg0] using c2026
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg13, unit195, neg14] using c2127
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, neg11] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg0, neg6, neg7, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, neg7, neg8] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg8] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg8] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg5, neg4] using c1795
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg1, unit240, unit239] using c1737
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg4] using c1742
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit285 : (z 285 = true) := by
    simpa [neg2, unit287] using c1541
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg3, unit308, unit285] using c1447
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, neg2] using c1493
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit234, unit284, unit236, unit237, unit240, unit191, unit145, neg0, neg1, neg3, neg6, neg9, neg10, neg11, neg12, neg14] using c3221
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit244, unit192, neg6] using c1977
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit185 : (z 185 = true) := by
    simpa [unit140, unit234, unit284, unit237, unit238, unit241, unit191, neg1, neg3, neg9, neg10] using c3227
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit184 : (z 184 = true) := by
    simpa [unit234, unit235, unit236] using c1536
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit236, unit184] using c1582
  have unit135 : (z 135 = true) := by
    simpa [unit186, unit185, unit140, unit241, unit191, neg1] using c3229
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit237, unit135, unit185] using c1630
  have unit189 : (z 189 = true) := by
    simpa [neg1, unit187] using c1725
  have unit138 : (z 138 = true) := by
    simpa [neg1, unit189, unit190] using c1778
  have unit139 : (z 139 = true) := by
    simpa [unit191, unit190, unit189] using c1829
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit141, unit189] using c2978
  have unit89 : (z 89 = true) := by
    simpa [unit141, unit140, unit139] using c1871
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit137] using c1668
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit187, unit135, unit137] using c1672
  have unit86 : ¬ (z 86 = true) := by
    simpa [neg1, unit136, unit138] using c1722
  have unit87 : (z 87 = true) := by
    simpa [unit86, unit85] using c1709
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit89] using c1810
  simpa [unit86, unit87, unit138, unit88] using c1765

theorem derive51_3231 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c3179 : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2847 : ¬ (z 52 = true) ∨ ¬ (z 102 = true) ∨ (z 59 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c3001 : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3210 : ¬ (z 283 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3211 : ¬ (z 286 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3215 : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true))
    (c3230 : ¬ (z 193 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) ∨ ¬ (z 146 = true) ∨ (z 148 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c3193 : ¬ (z 238 = true) ∨ (z 190 = true) ∨ (z 307 = true) ∨ (z 188 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3227 : (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 237 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3013 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ (z 138 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg2, neg3] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg1, neg2, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg1, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg2, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg2, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg2] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg2, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg1, neg2, neg3] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg3] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg1] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg1, neg2, neg3] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg1] using c2476
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit102 : (z 102 = true) := by
    simpa [unit152, unit153, unit103] using c2520
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg3, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit99 : (z 99 = true) := by
    simpa [unit151, unit150, neg0] using c2371
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3179
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg2, unit198, unit200] using c2277
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg0] using c2268
  have unit98 : (z 98 = true) := by
    simpa [unit148, neg0, unit150] using c2320
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit97 : (z 97 = true) := by
    simpa [unit98, neg0, unit99] using c2315
  have unit100 : (z 100 = true) := by
    simpa [unit99, unit150, unit98] using c2366
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit102] using c2460
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit153, unit101] using c2516
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit103, unit102] using c12
  have unit59 : (z 59 = true) := by
    simpa [unit52, unit102, unit103, unit104, unit105, unit106, unit107, unit108, unit109] using c2847
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit104, unit52] using c64
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit161, unit59, unit109] using c372
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit105, unit53] using c116
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit111, unit161, unit162] using c428
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit106, unit54] using c166
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit108, unit56] using c266
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit58, unit108] using c322
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit164, unit112, unit111] using c3001
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, unit164, unit165] using c578
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3210
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3211
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit286, unit291, unit292, unit194, unit243, unit242, unit97, unit146, unit147, unit196, unit247, unit197, neg3] using c3215
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit188, unit286, unit283, unit291, unit292, unit194, unit243, unit242, unit277, unit276, unit146, unit148, unit247, unit197, neg3] using c3230
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c2025
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit145 : (z 145 = true) := by
    simpa [unit197, unit196, unit195] using c2129
  have unit144 : (z 144 = true) := by
    simpa [unit194, unit195, unit196] using c2078
  have unit95 : (z 95 = true) := by
    simpa [unit147, unit146, unit145] using c2171
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit96 : (z 96 = true) := by
    simpa [unit95, unit97] using c2210
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit146, unit96] using c2165
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit145, unit95] using c2115
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit194, unit92, unit144] using c2022
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, unit193, unit192] using c1929
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit190] using c3028
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit190, neg3, unit188, unit242, unit295] using c3193
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit240, unit188, unit190] using c1777
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit286, unit236, unit237, unit186] using c2770
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit308, unit288] using c1597
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit308, unit285] using c1447
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c1391
  have unit185 : (z 185 = true) := by
    simpa [unit140, unit234, unit284, unit237, unit238, unit241, unit191, unit188, unit283, unit277, unit276] using c3227
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit135 : (z 135 = true) := by
    simpa [unit187, unit186, unit185] using c1629
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit236, unit186] using c1581
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit138] using c3013
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit235, unit185] using c1531
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit184, unit134] using c1523
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit183, unit133] using c1473
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit234, unit132, unit184] using c1480
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit233, unit131, unit183] using c1430
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit231] using c1283
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit279] using c1142
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit178 : (z 178 = true) := by
    simpa [unit230, unit229, unit228] using c1237
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c1276
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit230, unit178, unit180] using c1280
  have unit129 : (z 129 = true) := by
    simpa [unit181, unit180, unit179] using c1329
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit180] using c1323
  simpa [unit130, unit129, unit131] using c1368

theorem derive51_3232 (z : ℕ → Bool)
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 235 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg7, neg1, neg4] using c1480
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg7, neg0] using c1484
  have unit183 : (z 183 = true) := by
    simpa [neg4, neg0, neg8] using c1531
  have unit232 : (z 232 = true) := by
    simpa [unit233, neg7] using c1433
  have unit131 : (z 131 = true) := by
    simpa [neg1, unit183, neg2] using c1473
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, neg6, neg5] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, neg5] using c1292
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit231] using c1283
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg3, unit279] using c1142
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit178 : (z 178 = true) := by
    simpa [unit230, unit229, unit228] using c1237
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c1276
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit230, unit178, unit180] using c1280
  have unit129 : (z 129 = true) := by
    simpa [unit181, unit180, unit179] using c1329
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit180] using c1323
  simpa [unit130, unit129, unit131] using c1368

theorem derive51_3233 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1640 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    : ¬ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 288 = true) ∨ (z 287 = true) ∨ ¬ (z 291 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit289 : (z 289 = true) := by
    simpa [unit309, neg3, neg0] using c1643
  have unit238 : (z 238 = true) := by
    simpa [neg0, neg2, neg1] using c1640
  have unit290 : (z 290 = true) := by
    simpa [unit289, neg4] using c1742
  simpa [neg5, unit238, neg2, unit290] using c1696

theorem derive51_3234 (z : ℕ → Bool)
    (c3013 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ (z 138 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    : (z 136 = true) ∨ ¬ (z 189 = true) ∨ (z 188 = true) ∨ ¬ (z 135 = true) ∨ (z 191 = true) ∨ (z 240 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit138 : (z 138 = true) := by
    simpa [neg0, neg3] using c3013
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, neg3] using c1668
  have unit190 : (z 190 = true) := by
    simpa [neg5, neg2, unit138] using c1777
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, neg1] using c1773
  simpa [unit139, neg4, unit190, neg1] using c1829

theorem derive51_3235 (z : ℕ → Bool)
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c3234 : (z 136 = true) ∨ ¬ (z 189 = true) ∨ (z 188 = true) ∨ ¬ (z 135 = true) ∨ (z 191 = true) ∨ (z 240 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c3232 : ¬ (z 235 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true))
    : ¬ (z 135 = true) ∨ ¬ (z 277 = true) ∨ (z 191 = true) ∨ (z 240 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg5, neg0, neg11] using c1630
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, neg6] using c1676
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit187] using c1725
  have unit136 : (z 136 = true) := by
    simpa [unit189, unit188, neg0, neg2, neg3] using c3234
  have unit134 : (z 134 = true) := by
    simpa [neg0, neg6, unit136] using c1623
  have unit133 : (z 133 = true) := by
    simpa [unit134, neg11, neg0] using c1573
  have unit132 : (z 132 = true) := by
    simpa [unit133, neg7, unit134] using c1523
  simpa [neg4, unit132, unit133, neg1, neg7, neg8, neg9, neg10, neg11] using c3232

theorem derive51_3236 (z : ℕ → Bool)
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c3229 : (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    : (z 135 = true) ∨ (z 188 = true) ∨ (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit187 : (z 187 = true) := by
    simpa [neg0, neg4, neg5] using c1629
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg0, neg4, neg5, neg3, neg2, neg1] using c3229
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg1, unit187] using c1726
  have unit136 : (z 136 = true) := by
    simpa [neg1, unit187, neg4] using c1679
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg3, unit189, neg2] using c1827
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, unit136, unit187] using c1673
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  simpa [unit137, unit136, unit138] using c1718

theorem derive51_3237 (z : ℕ → Bool)
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3231 : ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c3233 : ¬ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 288 = true) ∨ (z 287 = true) ∨ ¬ (z 291 = true) ∨ (z 307 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1644 : (z 237 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c1747 : (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 291 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c2848 : ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c3001 : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c3236 : (z 135 = true) ∨ (z 188 = true) ∨ (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c3235 : ¬ (z 135 = true) ∨ ¬ (z 277 = true) ∨ (z 191 = true) ∨ (z 240 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    : ¬ (z 184 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit285 : (z 285 = true) := by
    simpa [neg1, neg2] using c1491
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg2, unit285] using c1542
  have unit288 : (z 288 = true) := by
    simpa [unit287, neg2] using c1591
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg1, unit285] using c1442
  have unit282 : (z 282 = true) := by
    simpa [unit283, neg1] using c1391
  have unit308 : (z 308 = true) := by
    simpa [neg6] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit308] using c46
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, neg1, neg2] using c1493
  have unit300 : (z 300 = true) := by
    simpa [neg5, neg6] using c3147
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg4, neg5, neg6] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg6] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg4, neg5, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg4, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg5, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg5, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg5, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg5] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg5, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg4, neg5, neg6] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg6] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg4] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg4, neg5, neg6] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg4, neg5, neg6] using c3231
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, unit200, unit199] using c2279
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg4] using c2476
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit102 : (z 102 = true) := by
    simpa [unit152, unit153, unit103] using c2520
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg6, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit236 : (z 236 = true) := by
    simpa [neg2, unit234, neg0] using c1535
  have unit186 : (z 186 = true) := by
    simpa [neg3, unit236, neg0] using c1582
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit288, unit287, unit291, neg6] using c3233
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c1634
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c1683
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, neg3] using c1585
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit237, unit287, unit288] using c1644
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit289, unit308, unit291] using c1747
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit309, unit290, unit292] using c1793
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c1784
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c1833
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit293, unit241, unit243] using c1885
  have unit59 : (z 59 = true) := by
    simpa [unit245, unit242, unit246, unit296, unit295, unit299, unit249, neg5, unit200, unit253, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, unit109] using c2848
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit161, unit59, unit109] using c372
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit59, unit105, unit108] using c2791
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit111, unit161, unit162] using c428
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit103, unit102] using c12
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit104, unit52] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit105, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit106, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit108, unit56] using c266
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit58, unit108] using c322
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit164, unit112, unit111] using c3001
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, unit164, unit165] using c578
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit290, unit238, unit240] using c1735
  have unit135 : (z 135 = true) := by
    simpa [unit188, unit191, unit241, unit186, neg3] using c3236
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit135, unit191, unit240, unit235, unit237, unit186, neg0, unit282, unit283, unit234, neg3] using c3235
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit277] using c1041
  simpa [unit275, unit274, unit276] using c992

theorem derive51_3238 (z : ℕ → Bool)
    (c2793 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 242 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit195 : (z 195 = true) := by
    simpa [neg1, neg4, neg5, neg6, neg0] using c2793
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7] using c3180
  have unit145 : (z 145 = true) := by
    simpa [neg7, neg1, unit195] using c2129
  simpa [unit146, unit145, neg2] using c2168

theorem derive51_3239 (z : ℕ → Bool)
    (c2761 : ¬ (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ ¬ (z 98 = true))
    (c2798 : ¬ (z 145 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c2309 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    : ¬ (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 99 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg0, neg4, neg1, neg2] using c2761
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg0, neg1, neg2, neg4] using c2798
  simpa [unit98, unit97, neg3] using c2309

theorem derive51_3240 (z : ℕ → Bool)
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c3212 : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ (z 244 = true))
    (c1578 : (z 134 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    : (z 290 = true) ∨ (z 184 = true) ∨ (z 287 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 239 = true) ∨ (z 191 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0, neg9] using c1742
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg11, neg0, neg10] using c1793
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg11, neg2, unit289] using c1643
  have unit235 : (z 235 = true) := by
    simpa [neg2, unit237, neg4] using c1585
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg1, neg3, unit235] using c1536
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c1633
  have unit188 : (z 188 = true) := by
    simpa [unit240, neg5, unit238] using c1737
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, neg5] using c1686
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg5, unit187] using c1732
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, unit188] using c1681
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit237, neg4, unit187] using c1630
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit240, neg6, unit188, neg7, neg8] using c3212
  have unit134 : (z 134 = true) := by
    simpa [neg1, neg4, unit186] using c1578
  have unit138 : (z 138 = true) := by
    simpa [unit190, unit189, unit188] using c1779
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1618
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit188, unit138] using c1723
  simpa [unit136, unit135, unit137] using c1667

theorem derive51_3241 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3231 : ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c3239 : ¬ (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 99 = true) ∨ (z 197 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c3209 : (z 286 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c3237 : ¬ (z 184 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3240 : (z 290 = true) ∨ (z 184 = true) ∨ (z 287 = true) ∨ (z 234 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 239 = true) ∨ (z 191 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 309 = true))
    : (z 286 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg2, neg3, neg4] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg2, neg3, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg3] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg3, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg2, neg3, neg4] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg2] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg2, neg3, neg4] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg2, neg3, neg4] using c3231
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, unit200, unit199] using c2279
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit242 : (z 242 = true) := by
    simpa [unit196, unit147, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit201, unit149, unit151] using c2369
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit148, unit99, unit197] using c3239
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg0, unit241, unit191, unit291, unit292, unit194, unit244, unit242, neg4] using c3209
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, unit308, unit288] using c1597
  have unit285 : (z 285 = true) := by
    simpa [neg0, unit287] using c1541
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit308, unit285] using c1447
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, neg0] using c1493
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit284, neg0, neg1, neg2, neg3, neg4] using c3237
  simpa [unit290, unit184, unit287, unit234, neg1, unit239, unit191, unit194, unit244, unit291, unit292, unit309] using c3240

theorem derive51_3242 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3231 : ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c3239 : ¬ (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 99 = true) ∨ (z 197 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c3199 : (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 286 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg2, neg3] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg1, neg2, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg1, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg2, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg2, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg2] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg2, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg1, neg2, neg3] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg3] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg1] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg1, neg2, neg3] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg1, neg2, neg3] using c3231
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, unit200, unit199] using c2279
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit242 : (z 242 = true) := by
    simpa [unit196, unit147, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit201, unit149, unit151] using c2369
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit148, unit99, unit197] using c3239
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit240, neg0, unit294] using c3196
  have unit188 : (z 188 = true) := by
    simpa [neg0, unit242, neg1, neg2, neg3] using c3199
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, unit237, unit239] using c1688
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit239] using c1731
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit191] using c1825
  simpa [unit189, unit188, unit190] using c1776

theorem derive51_3243 (z : ℕ → Bool)
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c3214 : (z 191 = true) ∨ (z 144 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c3212 : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ (z 244 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c2764 : ¬ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true) ∨ (z 194 = true) ∨ (z 145 = true) ∨ (z 198 = true) ∨ (z 148 = true))
    : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 193 = true) ∨ (z 145 = true) ∨ (z 194 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 243 = true) ∨ (z 198 = true) ∨ (z 148 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg2, neg4, neg8, neg3] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, neg8, neg5] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg5] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg7, neg6] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg6] using c1742
  have unit308 : (z 308 = true) := by
    simpa [neg11] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg11, unit308] using c46
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg1, unit308, unit288] using c1597
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit309, unit287, unit289] using c1643
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg5] using c2762
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg8, neg5] using c1934
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, neg0] using c1735
  have unit144 : (z 144 = true) := by
    simpa [unit191, neg2, neg0, neg1, neg6, neg7, neg4, neg8, neg5, neg11] using c3214
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, unit239] using c1686
  have unit189 : (z 189 = true) := by
    simpa [neg0, unit239, unit187] using c1732
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit240, unit191, neg0, neg4, unit244] using c3212
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c1875
  have unit141 : (z 141 = true) := by
    simpa [unit191, unit192, neg2] using c1928
  have unit142 : (z 142 = true) := by
    simpa [neg4, neg2, unit192] using c1979
  have unit143 : (z 143 = true) := by
    simpa [unit142, neg2, unit141] using c1974
  simpa [unit144, unit143, unit142, neg4, neg3, neg9, neg10] using c2764

theorem derive51_3244 (z : ℕ → Bool)
    (c1674 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1771 : (z 87 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true))
    (c1765 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 88 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    : ¬ (z 136 = true) ∨ (z 90 = true) ∨ ¬ (z 138 = true) ∨ (z 139 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 187 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit137 : (z 137 = true) := by
    simpa [neg0, neg5, neg4] using c1674
  have unit86 : ¬ (z 86 = true) := by
    simpa [neg6, neg0, neg2] using c1722
  have unit87 : (z 87 = true) := by
    simpa [neg3, neg2, unit137] using c1771
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit86, unit87, neg2] using c1765
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit88, unit87] using c1810
  simpa [unit89, unit88, neg1] using c1859

theorem derive51_3245 (z : ℕ → Bool)
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c3226 : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    : (z 182 = true) ∨ (z 231 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit282 : (z 282 = true) := by
    simpa [neg5, neg4] using c1391
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg1, neg5, unit282] using c1345
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg6, unit279] using c1142
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit226 : (z 226 = true) := by
    simpa [neg7, neg6, unit278] using c1094
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c1134
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg3, neg2] using c1437
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit232, neg2, neg3, neg4, neg5, neg6, neg7] using c3226
  have unit230 : (z 230 = true) := by
    simpa [neg1, unit232] using c1333
  have unit181 : (z 181 = true) := by
    simpa [neg0, unit183] using c1425
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit280, unit228, unit230] using c1238
  have unit179 : (z 179 = true) := by
    simpa [neg1, unit230, unit229] using c1287
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c1326
  simpa [unit178, unit179, unit230, unit180] using c1281

theorem derive51_3246 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3231 : ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c2848 : ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true) ∨ (z 299 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 59 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 109 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c3001 : ¬ (z 114 = true) ∨ ¬ (z 59 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true) ∨ (z 111 = true))
    (c3239 : ¬ (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 99 = true) ∨ (z 197 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2976 : ¬ (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c3242 : ¬ (z 286 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3209 : (z 286 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c3241 : (z 286 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c3243 : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 193 = true) ∨ (z 145 = true) ∨ (z 194 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 243 = true) ∨ (z 198 = true) ∨ (z 148 = true) ∨ (z 307 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c3227 : (z 185 = true) ∨ ¬ (z 140 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 237 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c3222 : (z 187 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c3225 : (z 135 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 233 = true) ∨ (z 185 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 238 = true) ∨ (z 188 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1919 : (z 192 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 90 = true))
    (c3244 : ¬ (z 136 = true) ∨ (z 90 = true) ∨ ¬ (z 138 = true) ∨ (z 139 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 187 = true) ∨ (z 188 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c3223 : ¬ (z 231 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 283 = true))
    (c3245 : (z 182 = true) ∨ (z 231 = true) ∨ ¬ (z 233 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c3224 : ¬ (z 182 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ (z 185 = true) ∨ (z 234 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit300 : (z 300 = true) := by
    simpa [neg1, neg2] using c3147
  have unit208 : (z 208 = true) := by
    simpa [neg2] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, neg1, neg2] using c3177
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg0, neg1, neg2] using c3175
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg2, unit208, unit258] using c196
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg0, neg1, unit309] using c3173
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg0, unit254] using c2438
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [neg1, unit252] using c2333
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg1, unit302, unit300] using c2295
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg1, unit252] using c2335
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1, unit251] using c2284
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg2] using c3149
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg1] using c2233
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg0] using c2476
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg0] using c2429
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit150 : (z 150 = true) := by
    simpa [neg0, neg1, neg2] using c3178
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit102 : (z 102 = true) := by
    simpa [unit152, unit153, unit103] using c2520
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg0, neg1, neg2] using c3231
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit201, unit149, unit151] using c2369
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, unit200, unit199] using c2279
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit242 : (z 242 = true) := by
    simpa [unit196, unit147, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit59 : (z 59 = true) := by
    simpa [unit245, unit242, unit246, unit296, unit295, unit299, unit249, neg1, unit200, unit253, unit203, unit204, unit153, unit103, unit104, unit105, unit106, unit107, unit108, unit109] using c2848
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit161, unit59, unit109] using c372
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit59, unit105, unit108] using c2791
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit111, unit161, unit162] using c428
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit103, unit102] using c12
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit104, unit52] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit105, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit106, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit108, unit56] using c266
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit58, unit108] using c322
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit164, unit112, unit111] using c3001
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit148, unit99, unit197] using c3239
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, unit164, unit165] using c578
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit221, unit220, unit168] using c2976
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg1, neg2] using c3242
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit286, unit241, unit191, unit291, unit292, unit194, unit244, unit242, neg2] using c3209
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit308, unit288] using c1597
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit286, neg0, neg1, neg2] using c3241
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit309, unit287, unit289] using c1643
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit308, unit285] using c1447
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, unit286] using c1493
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit286, unit193, unit145, unit194, unit242, unit291, unit292, unit243, unit198, unit148, neg2] using c3243
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit185, unit234, unit284, unit237, unit238, unit241, unit191, unit188, unit283, unit277, unit276] using c3227
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit187 : (z 187 = true) := by
    simpa [unit185, unit234, unit284, unit236, unit237, unit188, unit283, unit277, unit276] using c3222
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c1726
  have unit190 : (z 190 = true) := by
    simpa [unit188, unit187] using c3028
  have unit135 : (z 135 = true) := by
    simpa [unit187, unit233, unit185, unit234, unit284, unit238, unit188, unit283, unit277, unit276] using c3225
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit241, unit189, unit191] using c1827
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c1876
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit244, unit192, unit194] using c1977
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit192, unit140, unit142] using c1919
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit90, unit138, unit139, unit135, unit187, unit188] using c3244
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit136, unit188, unit187] using c1679
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit184, unit233, unit234, unit283] using c3223
  have unit182 : (z 182 = true) := by
    simpa [unit231, unit233, unit234, unit284, unit283, unit277, unit276] using c3245
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit184] using c1476
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit182, unit184, unit185, unit234] using c3224
  have unit133 : (z 133 = true) := by
    simpa [unit185, unit184, unit183] using c1529
  simpa [unit134, unit133, unit135] using c1568

theorem derive51_3248 (z : ℕ → Bool)
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c2978 : ¬ (z 138 = true) ∨ (z 137 = true) ∨ (z 141 = true) ∨ ¬ (z 189 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 189 = true) ∨ (z 243 = true) ∨ (z 194 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg0, neg1, neg3] using c1773
  have unit141 : (z 141 = true) := by
    simpa [neg1, neg0, neg3] using c2978
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, neg1] using c1818
  have unit193 : (z 193 = true) := by
    simpa [neg4, neg6, unit141] using c1927
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, neg2] using c1923
  simpa [unit142, neg5, unit193, neg2] using c1979

theorem derive51_3257 (z : ℕ → Bool)
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1189 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 229 = true))
    : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg5, neg4] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg0, neg1] using c1334
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, neg4] using c1292
  have unit229 : (z 229 = true) := by
    simpa [unit230, neg0] using c1283
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg3, unit279] using c1142
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg6, neg2, unit278] using c1096
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit278, unit228] using c1139
  simpa [unit227, unit228, unit279, unit229] using c1189

theorem derive51_3264 (z : ℕ → Bool)
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    : ¬ (z 200 = true) ∨ ¬ (z 199 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 202 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit252 : (z 252 = true) := by
    simpa [neg2, neg5, neg0] using c2335
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg4, unit252, neg0] using c2382
  simpa [unit201, neg0, neg3, neg1] using c2332

theorem derive51_3265 (z : ℕ → Bool)
    (c3264 : ¬ (z 200 = true) ∨ ¬ (z 199 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 202 = true) ∨ (z 250 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    : ¬ (z 199 = true) ∨ (z 302 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ (z 202 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg2] using c3264
  have unit201 : (z 201 = true) := by
    simpa [unit200, neg4] using c2375
  simpa [unit200, neg0, unit201] using c2326

theorem derive51_3266 (z : ℕ → Bool)
    (c2955 : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c3265 : ¬ (z 199 = true) ∨ (z 302 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ (z 202 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    : (z 243 = true) ∨ (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit245 : (z 245 = true) := by
    simpa [neg0, neg4] using c2955
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg0, neg4] using c1934
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg0, neg3, neg2] using c1944
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg1, unit244, unit245] using c2036
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, neg2] using c1992
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c2041
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c2084
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit246, unit296, unit297] using c2094
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c2133
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c2142
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg7, neg6, unit248] using c2240
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit299, neg6] using c2244
  have unit251 : (z 251 = true) := by
    simpa [neg7, unit249] using c2283
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit299, unit247, unit249] using c2185
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, neg6] using c2292
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit302, neg7, unit251, neg5] using c3265
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c2225
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c2276
  have unit201 : (z 201 = true) := by
    simpa [unit200, neg5] using c2375
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit200, neg7, unit251] using c2336
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg5, unit201] using c2426
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit252, unit200, neg5] using c2377
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit204 : (z 204 = true) := by
    simpa [unit203, neg5] using c2475
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit203, unit253, unit254] using c2486
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit306] using c38
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit205, unit204, unit155] using c26
  have unit153 : (z 153 = true) := by
    simpa [unit203, unit204, unit154] using c2528
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, unit204] using c2524
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  simpa [unit151, unit150, unit152] using c2417

theorem derive51_3267 (z : ℕ → Bool)
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3266 : (z 243 = true) ∨ (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1990 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 243 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c3148 : (z 297 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ ¬ (z 300 = true))
    (c2140 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    : (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg4, neg5] using c3246
  have unit300 : (z 300 = true) := by
    simpa [neg4, neg5] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit243 : (z 243 = true) := by
    simpa [neg0, neg1, neg2, neg3, unit202, unit300, neg4] using c3266
  have unit295 : (z 295 = true) := by
    simpa [unit309, neg2, unit243] using c1943
  have unit244 : (z 244 = true) := by
    simpa [unit243, neg1, neg3] using c1940
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg5, unit244, neg1] using c1996
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit295, unit243] using c1990
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c2042
  have unit246 : (z 246 = true) := by
    simpa [neg0, unit245, unit244] using c2037
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c2091
  have unit247 : (z 247 = true) := by
    simpa [unit297, unit296, unit300] using c3148
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit298, unit246] using c2140
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit300] using c2192
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, unit300, unit248] using c2240
  simpa [unit249, unit248, unit299, unit247] using c2190

theorem derive51_3268 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2038 : (z 296 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1990 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 243 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c3148 : (z 297 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ ¬ (z 300 = true))
    : ¬ (z 244 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit308 : (z 308 = true) := by
    simpa [neg6] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit308] using c46
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg6, neg0, neg2] using c1996
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit296, neg1, neg0] using c2038
  have unit243 : (z 243 = true) := by
    simpa [neg4, neg0] using c1934
  have unit295 : (z 295 = true) := by
    simpa [unit309, neg3, unit243] using c1943
  have unit245 : (z 245 = true) := by
    simpa [neg0, unit295, unit243] using c1990
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c2042
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c2084
  simpa [unit297, unit296, unit247, neg5] using c3148

theorem derive51_3269 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c3267 : (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3268 : ¬ (z 244 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 294 = true) ∨ (z 293 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    (c2955 : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    : (z 293 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit294 : (z 294 = true) := by
    simpa [neg0, neg1] using c1891
  have unit194 : (z 194 = true) := by
    simpa [unit294, neg0, neg2, neg3, neg4] using c3267
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit294, neg0, neg2, unit300, neg4] using c3268
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit294, neg2] using c1940
  have unit245 : (z 245 = true) := by
    simpa [unit243, neg2] using c2955
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit243, neg0, unit294] using c1944
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c1992
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c2041
  have unit246 : (z 246 = true) := by
    simpa [unit296, unit244, unit194] using c2035
  have unit298 : (z 298 = true) := by
    simpa [unit309, unit296, unit246] using c2093
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit300] using c2192
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit297, unit245] using c2090
  simpa [neg4, unit247, unit297, unit299] using c2146

theorem derive51_3270 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3269 : (z 293 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c1897 : (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 294 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2197 : (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 300 = true))
    : (z 292 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit293 : (z 293 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3269
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg0, unit293, unit308] using c1897
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c1942
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c1991
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit295, unit296, unit308] using c2047
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c2092
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c2141
  simpa [unit298, unit299, unit308, unit300] using c2197

theorem derive51_3272 (z : ℕ → Bool)
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, neg3, neg0] using c2240
  simpa [unit249, neg0, neg1, neg2] using c2190

theorem derive51_3273 (z : ℕ → Bool)
    (c3272 : ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c3272
  have unit249 : (z 249 = true) := by
    simpa [unit248, neg2] using c2233
  simpa [unit248, neg1, unit249] using c2184

theorem derive51_3277 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2955 : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true))
    : ¬ (z 296 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ (z 247 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit308 : (z 308 = true) := by
    simpa [neg6] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit308] using c46
  have unit295 : (z 295 = true) := by
    simpa [neg0, unit308, neg1] using c2047
  have unit246 : (z 246 = true) := by
    simpa [neg2, neg1, neg0] using c2095
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit309, neg4, unit295] using c1946
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg3, unit246, neg1] using c2090
  simpa [unit243, unit245, neg5] using c2955

theorem derive51_3281 (z : ℕ → Bool)
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    : ¬ (z 296 = true) ∨ ¬ (z 298 = true) ∨ (z 247 = true) ∨ (z 242 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg4, neg0, neg1] using c2096
  have unit245 : (z 245 = true) := by
    simpa [unit246, neg2] using c2083
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, neg0] using c2040
  have unit243 : (z 243 = true) := by
    simpa [neg3, unit244] using c1933
  simpa [unit244, unit243, unit245] using c1984

theorem derive51_3282 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2197 : (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 300 = true))
    (c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c3281 : ¬ (z 296 = true) ∨ ¬ (z 298 = true) ∨ (z 247 = true) ∨ (z 242 = true) ∨ (z 309 = true))
    (c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    : ¬ (z 299 = true) ∨ (z 247 = true) ∨ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit298 : (z 298 = true) := by
    simpa [neg0, unit308, unit300] using c2197
  have unit297 : (z 297 = true) := by
    simpa [neg1, unit298, neg0] using c2144
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit298, neg1, neg2, unit309] using c3281
  have unit246 : (z 246 = true) := by
    simpa [unit296, unit297, unit298] using c2094
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg1, unit246] using c2134
  have unit249 : (z 249 = true) := by
    simpa [unit248, neg3] using c2233
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg3, unit249] using c2284
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit309, unit249, neg0] using c2246
  have unit252 : (z 252 = true) := by
    simpa [unit251, neg3] using c2333
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c2292
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, unit252] using c2393
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit251, unit252, unit303] using c2389
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c2434
  have unit305 : (z 305 = true) := by
    simpa [unit253, unit304, unit303] using c2445
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c2483
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit308, unit304] using c2498
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit309, unit255, unit305] using c2546
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit254, unit255, unit306] using c2539
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit306] using c38
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit255] using c30
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  simpa [unit206, unit207, unit258, unit208] using c139

theorem derive51_3283 (z : ℕ → Bool)
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c3265 : ¬ (z 199 = true) ∨ (z 302 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ (z 202 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    : (z 249 = true) ∨ (z 299 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit251 : (z 251 = true) := by
    simpa [neg5, neg0] using c2283
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg0, neg1, neg4] using c2244
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg1, neg2, neg0] using c2185
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, neg4] using c2292
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit302, neg5, unit251, neg3] using c3265
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c2225
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c2276
  have unit201 : (z 201 = true) := by
    simpa [unit200, neg3] using c2375
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit200, neg5, unit251] using c2336
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit252, unit200, neg3] using c2377
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg3, unit201] using c2426
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit204 : (z 204 = true) := by
    simpa [unit203, neg3] using c2475
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit203, unit253, unit254] using c2486
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit306] using c38
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit205, unit204, unit155] using c26
  have unit153 : (z 153 = true) := by
    simpa [unit203, unit204, unit154] using c2528
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, unit204] using c2524
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  simpa [unit151, unit150, unit152] using c2417

theorem derive51_3284 (z : ℕ → Bool)
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3282 : ¬ (z 299 = true) ∨ (z 247 = true) ∨ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3283 : (z 249 = true) ∨ (z 299 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    : (z 247 = true) ∨ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg2, neg3] using c3246
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3282
  have unit249 : (z 249 = true) := by
    simpa [unit299, neg0, unit202, unit300, neg2] using c3283
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg2, unit249] using c2284
  have unit301 : (z 301 = true) := by
    simpa [unit309, unit299, unit249] using c2243
  have unit252 : (z 252 = true) := by
    simpa [unit251, neg2] using c2333
  have unit302 : (z 302 = true) := by
    simpa [neg2, unit301, unit300] using c2295
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit309, unit252, unit302] using c2396
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, unit301] using c2348
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit251, unit252, unit303] using c2389
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c2434
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c2483
  have unit256 : (z 256 = true) := by
    simpa [unit309, unit305, unit255] using c2543
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit254, unit255, unit306] using c2539
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit255] using c30
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  simpa [unit257, unit207, unit206, neg3] using c3152

theorem derive51_3285 (z : ℕ → Bool)
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 249 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg3, neg0, neg2] using c2240
  simpa [unit248, neg1, neg0] using c2184

theorem derive51_3286 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3273 : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true))
    (c3285 : ¬ (z 249 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2440 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    : ¬ (z 252 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, neg2, unit300] using c3273
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1, unit300, neg2] using c3285
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit299, unit300] using c2244
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c2292
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit251 : (z 251 = true) := by
    simpa [neg2, unit249] using c2283
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg2, neg3] using c3246
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, neg0] using c2393
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit303, unit251] using c2390
  have unit200 : (z 200 = true) := by
    simpa [neg2, unit251, neg0] using c2336
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit304, neg0] using c2440
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit253, unit303] using c2446
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, neg0, unit200] using c2382
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c2425
  have unit205 : (z 205 = true) := by
    simpa [unit256, unit306] using c3107
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit305, unit203, unit253] using c2488
  simpa [unit255, unit254, unit205] using c2534

theorem derive51_3287 (z : ℕ → Bool)
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3273 : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true))
    (c3285 : ¬ (z 249 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3286 : ¬ (z 252 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    : ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg1, neg2] using c3246
  have unit300 : (z 300 = true) := by
    simpa [neg1, neg2] using c3147
  have unit208 : (z 208 = true) := by
    simpa [neg2] using c3165
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg0, neg1, unit300] using c3273
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, unit300, neg1] using c3285
  have unit251 : (z 251 = true) := by
    simpa [neg1, unit249] using c2283
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit299, unit300] using c2244
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c2292
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, neg1, neg2] using c3286
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg1, unit252] using c2335
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit252, unit200, unit202] using c2377
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg2] using c3149
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit203, unit253, unit254] using c2486
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit205, unit204, unit155] using c26
  have unit153 : (z 153 = true) := by
    simpa [unit203, unit204, unit154] using c2528
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, unit204] using c2524
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  simpa [unit151, unit150, unit152] using c2417

theorem derive51_3288 (z : ℕ → Bool)
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c3283 : (z 249 = true) ∨ (z 299 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    : ¬ (z 251 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, neg0] using c2284
  have unit299 : (z 299 = true) := by
    simpa [unit249, neg1, neg2, neg3, neg4] using c3283
  have unit301 : (z 301 = true) := by
    simpa [unit249, neg3, unit299] using c2245
  have unit302 : (z 302 = true) := by
    simpa [neg4, unit301, neg3] using c2295
  have unit303 : (z 303 = true) := by
    simpa [unit302, neg5, unit301] using c2348
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg4, neg0, unit302] using c2339
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, neg0] using c2384
  have unit304 : (z 304 = true) := by
    simpa [unit252, unit303, unit302] using c2395
  have unit305 : (z 305 = true) := by
    simpa [unit253, unit304, unit303] using c2445
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit306 : (z 306 = true) := by
    simpa [unit305, neg5, unit304] using c2498
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit305] using c2489
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit306, unit305] using c2545
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : (z 258 = true) := by
    simpa [unit257, neg5, unit256] using c96
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  simpa [unit205, unit206, unit257, unit207] using c87

theorem derive51_3289 (z : ℕ → Bool)
    (c3287 : ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3288 : ¬ (z 251 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) ∨ ¬ (z 308 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3284 : (z 247 = true) ∨ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3270 : (z 292 = true) ∨ ¬ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c3277 : ¬ (z 296 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ (z 247 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    : (z 299 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg1, neg2] using c3287
  have unit300 : (z 300 = true) := by
    simpa [neg1, neg2] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg1, neg2] using c3246
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit247, unit202, unit300, neg1, unit308] using c3288
  have unit249 : (z 249 = true) := by
    simpa [neg1, unit251] using c2283
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg1, unit249, unit300] using c2240
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit242 : (z 242 = true) := by
    simpa [unit247, neg1, neg2] using c3284
  have unit292 : (z 292 = true) := by
    simpa [unit242, neg1, neg2] using c3270
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg0, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, neg0] using c2141
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit247, unit246, unit297] using c2090
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit308, unit297] using c2047
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit296, unit297, unit298, unit247, unit242, neg2] using c3277
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c1892
  simpa [unit244, unit294, unit295, unit296] using c1994

theorem derive51_3290 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3246 : ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3287 : ¬ (z 247 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3284 : (z 247 = true) ∨ (z 242 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3288 : ¬ (z 251 = true) ∨ (z 247 = true) ∨ (z 202 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true) ∨ ¬ (z 308 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3289 : (z 299 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2197 : (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 300 = true))
    (c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2090 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2955 : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1940 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 242 = true))
    : (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit300 : (z 300 = true) := by
    simpa [neg0, neg1] using c3147
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg0, neg1] using c3246
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, neg1] using c3287
  have unit242 : (z 242 = true) := by
    simpa [unit247, neg0, neg1] using c3284
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit247, unit202, unit300, neg0, unit308] using c3288
  have unit249 : (z 249 = true) := by
    simpa [neg0, unit251] using c2283
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, unit249, unit300] using c2240
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit299 : (z 299 = true) := by
    simpa [neg0, neg1] using c3289
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit308, unit300] using c2197
  have unit297 : (z 297 = true) := by
    simpa [unit247, unit298, unit299] using c2144
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit309, unit246, unit298] using c2096
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit247, unit246, unit297] using c2090
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit243 : (z 243 = true) := by
    simpa [unit245, unit242] using c2955
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  simpa [unit244, unit243, unit294, unit242] using c1940

theorem derive51_3291 (z : ℕ → Bool)
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    : (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 249 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit201 : (z 201 = true) := by
    simpa [neg0, neg1] using c2375
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, unit201] using c2326
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, neg3, neg2] using c2232
  simpa [unit199, unit198, neg0] using c2275

theorem derive51_3292 (z : ℕ → Bool)
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, neg2] using c2126
  simpa [unit195, neg1, neg0] using c2075

theorem derive51_3293 (z : ℕ → Bool)
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    : ¬ (z 198 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 249 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit304 : (z 304 = true) := by
    simpa [neg3, neg6] using c2391
  have unit199 : (z 199 = true) := by
    simpa [neg0, neg5, neg4] using c2232
  have unit200 : (z 200 = true) := by
    simpa [unit199, neg7, neg0] using c2282
  have unit201 : (z 201 = true) := by
    simpa [unit200, neg2, unit199] using c2332
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg6, unit200, neg7] using c2338
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg3, unit201, neg2] using c2388
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit253, neg3, unit304] using c2444
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit255 : (z 255 = true) := by
    simpa [unit254, neg1] using c2534
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit306, unit254, neg1] using c2538
  have unit203 : (z 203 = true) := by
    simpa [unit253, unit254, unit255] using c2486
  simpa [unit203, unit204, unit201, unit254] using c2732

theorem derive51_3294 (z : ℕ → Bool)
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2239 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 250 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c3293 : ¬ (z 198 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 249 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c685 : (z 269 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true))
    (c681 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 168 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c737 : (z 168 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c848 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 271 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1897 : (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 294 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c2819 : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1246 : (z 307 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    : ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit250 : (z 250 = true) := by
    simpa [neg3] using c3290
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, unit250, neg1] using c2296
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit248 : (z 248 = true) := by
    simpa [neg0, neg1, unit250] using c2239
  have unit197 : (z 197 = true) := by
    simpa [neg2, unit248, neg0] using c2186
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg2, unit248] using c2134
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg2, unit248, neg0] using c2189
  have unit245 : (z 245 = true) := by
    simpa [unit246, neg2] using c2083
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, neg1] using c2192
  have unit301 : (z 301 = true) := by
    simpa [unit309, unit299, neg0] using c2243
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit301, neg0] using c2290
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg3] using c3110
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit205, unit251, unit303, unit197, neg0, unit302, unit250] using c3293
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c2226
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c2275
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, unit197] using c3292
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit302, unit200, unit250] using c2338
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit251] using c2331
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c2376
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit253, unit303, unit304] using c2444
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c2425
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit205] using c2534
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit254] using c2481
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit257 : (z 257 = true) := by
    simpa [neg3, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit256, unit255] using c36
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit204, unit203] using c2526
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg3, unit208, unit258] using c196
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit204] using c21
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, unit206] using c79
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c126
  have unit209 : (z 209 = true) := by
    simpa [unit157, unit208, unit207] using c187
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit211, unit161] using c385
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit265 : (z 265 = true) := by
    simpa [unit309, unit263, unit213] using c443
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, unit214, unit264] using c496
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit215] using c531
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, unit164, unit214] using c538
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit216] using c633
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit219 : (z 219 = true) := by
    simpa [unit269, unit217, unit167] using c685
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit166, unit167, unit218] using c681
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit220 : (z 220 = true) := by
    simpa [unit168, unit219, unit218] using c737
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit272 : (z 272 = true) := by
    simpa [neg3, unit270, unit220] using c793
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit308, unit271] using c848
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : (z 293 = true) := by
    simpa [unit309, unit295, unit243] using c1943
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit169, unit170, unit221] using c831
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit192, unit191, unit242] using c1882
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit308, unit294] using c1897
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg3, unit241, unit293] using c1846
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg3, unit223, unit273] using c946
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit224 : (z 224 = true) := by
    simpa [unit172, unit223, unit222] using c937
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit239 : (z 239 = true) := by
    simpa [unit189, unit240, unit241] using c1786
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit239] using c1732
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit172, unit173, unit224] using c981
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit290, unit188, unit240] using c1738
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit239, unit187] using c2819
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit226, unit176] using c1135
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit285 : (z 285 = true) := by
    simpa [neg3, unit287, unit235] using c1543
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit286, unit236] using c1539
  have unit280 : (z 280 = true) := by
    simpa [unit309, unit278, unit228] using c1193
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, unit286] using c1496
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg3, unit229, unit279] using c1246
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  simpa [unit282, unit281, unit283] using c1341

theorem derive51_3295 (z : ℕ → Bool)
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    : (z 249 = true) ∨ (z 247 = true) ∨ ¬ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg2] using c2234
  simpa [unit248, neg1, neg0] using c2183

theorem derive51_3296 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3295 : (z 249 = true) ∨ (z 247 = true) ∨ ¬ (z 250 = true))
    (c3294 : ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    : ¬ (z 199 = true) ∨ ¬ (z 198 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit250 : (z 250 = true) := by
    simpa [neg3] using c3290
  have unit249 : (z 249 = true) := by
    simpa [neg2, unit250] using c3295
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit249, neg2, neg3] using c3294
  have unit302 : (z 302 = true) := by
    simpa [neg3, unit300, unit250] using c2293
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit308] using c3116
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit301, unit249] using c2290
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit302, unit250] using c2340
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit309, unit252, unit302] using c2396
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, unit301] using c2348
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit303, unit251] using c2390
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit253, unit303] using c2446
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit200 : (z 200 = true) := by
    simpa [neg0, unit250, neg1] using c2282
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit251, neg0] using c2332
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit252, unit200] using c2382
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit253, unit201] using c2432
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit304, unit202, unit252] using c2438
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit305, unit203, unit253] using c2488
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit254] using c2533
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, unit205, unit306] using c42
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit257, unit205, unit207] using c86
  have unit154 : (z 154 = true) := by
    simpa [unit255, unit205, unit206] using c32
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit155, unit154, unit205] using c28
  simpa [unit204, unit203, unit154] using c2526

theorem derive51_3297 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3295 : (z 249 = true) ∨ (z 247 = true) ∨ ¬ (z 250 = true))
    (c3294 : ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3296 : ¬ (z 199 = true) ∨ ¬ (z 198 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 198 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit250 : (z 250 = true) := by
    simpa [neg2] using c3290
  have unit249 : (z 249 = true) := by
    simpa [neg1, unit250] using c3295
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit249, neg1, neg2] using c3294
  have unit302 : (z 302 = true) := by
    simpa [neg2, unit300, unit250] using c2293
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit308] using c3116
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit301, unit249] using c2290
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit302, unit250] using c2340
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit309, unit252, unit302] using c2396
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, unit301] using c2348
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit303, unit251] using c2390
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg2, unit253, unit303] using c2446
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, neg1, neg2] using c3296
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, neg0] using c2276
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c2325
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit252] using c2381
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c2426
  have unit254 : (z 254 = true) := by
    simpa [unit202, unit253, unit252] using c2437
  have unit255 : (z 255 = true) := by
    simpa [unit203, unit254, unit253] using c2487
  have unit256 : (z 256 = true) := by
    simpa [unit309, unit305, unit255] using c2543
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit306, unit254] using c2540
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  simpa [neg2, unit205, unit306, unit257] using c42

theorem derive51_3298 (z : ℕ → Bool)
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3295 : (z 249 = true) ∨ (z 247 = true) ∨ ¬ (z 250 = true))
    (c3294 : ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3297 : ¬ (z 198 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2819 : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1239 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 230 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c2747 : (z 210 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1045 : (z 225 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c688 : (z 269 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    : (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit250 : (z 250 = true) := by
    simpa [neg1] using c3290
  have unit208 : (z 208 = true) := by
    simpa [neg1] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit249 : (z 249 = true) := by
    simpa [neg0, unit250] using c3295
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit249, neg0, neg1] using c3294
  have unit302 : (z 302 = true) := by
    simpa [neg1, unit300, unit250] using c2293
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit308] using c3116
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, unit301] using c2348
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit301, unit249] using c2290
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c2191
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit302, unit250] using c2340
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg0, unit299, unit298] using c2145
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit303, unit251] using c2390
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit309, unit252, unit302] using c2396
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, unit253, unit303] using c2446
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg0, neg1] using c3297
  have unit248 : (z 248 = true) := by
    simpa [unit198, unit249, unit250] using c2236
  have unit197 : (z 197 = true) := by
    simpa [neg0, unit248, unit249] using c2186
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg0, unit248] using c2134
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c2226
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit245 : (z 245 = true) := by
    simpa [unit246, neg0] using c2083
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c2275
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, unit197] using c3292
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit251] using c2331
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c2376
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit294 : (z 294 = true) := by
    simpa [neg1, unit296, unit244] using c1993
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c2425
  have unit254 : (z 254 = true) := by
    simpa [unit202, unit253, unit252] using c2437
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit305, unit203, unit253] using c2488
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit254] using c2481
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit192, unit191, unit242] using c1882
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit204, unit203] using c2526
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit204] using c21
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit239] using c1732
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, unit206] using c79
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, unit188] using c1735
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit237 : (z 237 = true) := by
    simpa [unit187, unit238, unit239] using c1686
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, unit208, unit258] using c196
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c126
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit239, unit187] using c2819
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit236] using c1582
  have unit287 : (z 287 = true) := by
    simpa [unit309, unit289, unit237] using c1643
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit287, unit237] using c1589
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit308, unit288] using c1597
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg1, unit235, unit287] using c1546
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit286, unit236] using c1539
  have unit233 : (z 233 = true) := by
    simpa [unit183, unit234, unit235] using c1486
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit233] using c1432
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit284, unit182, unit234] using c1438
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c1325
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit211, unit161] using c385
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit231, unit179] using c1285
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit230] using c1282
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c1226
  have unit214 : (z 214 = true) := by
    simpa [unit162, unit213, unit212] using c437
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit279 : (z 279 = true) := by
    simpa [neg1, unit281, unit229] using c1243
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit280, unit230] using c1239
  have unit227 : (z 227 = true) := by
    simpa [unit177, unit228, unit229] using c1186
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c1175
  have unit215 : (z 215 = true) := by
    simpa [unit210, unit214, unit208, unit259] using c2747
  have unit266 : (z 266 = true) := by
    simpa [neg1, unit264, unit214] using c493
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit309, unit228, unit280] using c1196
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit278, unit176, unit228] using c1138
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit227] using c1132
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit215] using c531
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit266, unit214] using c540
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit308, unit265] using c548
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c1142
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c1091
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c1084
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c1076
  have unit217 : (z 217 = true) := by
    simpa [unit165, unit216, unit215] using c587
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c1033
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit225, unit277, unit276] using c1045
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c1025
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg1, unit217, unit267] using c646
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c992
  have unit223 : (z 223 = true) := by
    simpa [unit275, unit225, unit173] using c985
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit224] using c982
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit269, unit167, unit217] using c688
  have unit222 : (z 222 = true) := by
    simpa [unit172, unit223, unit224] using c936
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit221, unit222] using c839
  simpa [unit309, unit272, unit274, unit222] using c893

theorem derive51_3299 (z : ℕ → Bool)
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c3115 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 200 = true) ∨ ¬ (z 252 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit247 : (z 247 = true) := by
    simpa [neg4] using c3298
  have unit250 : (z 250 = true) := by
    simpa [neg4] using c3290
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit302 : (z 302 = true) := by
    simpa [neg0, unit250, neg1] using c2338
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg2, unit250, neg0] using c2281
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit308] using c3115
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg4, unit250, unit302] using c2296
  have unit197 : (z 197 = true) := by
    simpa [neg2, unit199] using c2225
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  simpa [unit299, unit197, unit247, neg3] using c2188

theorem derive51_3300 (z : ℕ → Bool)
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2139 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 248 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c31 : (z 256 = true) ∨ (z 255 = true) ∨ (z 206 = true) ∨ ¬ (z 154 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c2863 : ¬ (z 262 = true) ∨ (z 309 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 259 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c1747 : (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 291 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1689 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 239 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1586 : (z 185 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c998 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 274 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c3257 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ (z 307 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    : (z 300 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ (z 194 = true) ∨ (z 195 = true) ∨ (z 299 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 248 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit160 : (z 160 = true) := by
    simpa [neg1, neg2] using c275
  have unit193 : (z 193 = true) := by
    simpa [neg5, neg6] using c2025
  have unit247 : (z 247 = true) := by
    simpa [neg13] using c3298
  have unit297 : (z 297 = true) := by
    simpa [neg13, neg7, unit247] using c2143
  have unit250 : (z 250 = true) := by
    simpa [neg13] using c3290
  have unit208 : (z 208 = true) := by
    simpa [neg13] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg13] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg13, unit308] using c46
  have unit302 : (z 302 = true) := by
    simpa [neg13, neg0, unit250] using c2293
  have unit298 : (z 298 = true) := by
    simpa [neg7, neg0] using c2191
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit309, neg11, unit302] using c2396
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, neg10] using c2348
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit298, neg12] using c2139
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit304, neg9, neg11] using c2438
  have unit245 : (z 245 = true) := by
    simpa [neg6, unit246, unit247] using c2086
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit309, unit246, unit298] using c2096
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, neg8] using c2484
  have unit244 : (z 244 = true) := by
    simpa [neg5, unit245, unit246] using c2036
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg13, neg4, unit306] using c42
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit255, neg3] using c31
  have unit294 : (z 294 = true) := by
    simpa [neg13, unit296, unit244] using c1993
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg5, unit193, unit244] using c1982
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c1934
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg13, unit208, unit258] using c196
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit210 : (z 210 = true) := by
    simpa [neg2, unit209, unit208] using c237
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit211 : (z 211 = true) := by
    simpa [neg1, unit210, unit209] using c287
  have unit240 : (z 240 = true) := by
    simpa [unit292, unit242, unit190] using c1835
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit263 : (z 263 = true) := by
    simpa [neg13, unit261, unit211] using c343
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit262, unit210] using c340
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg1, unit160, unit211] using c331
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : (z 290 = true) := by
    simpa [unit309, unit292, unit240] using c1793
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit264 : (z 264 = true) := by
    simpa [unit262, unit309, unit263, unit210, unit259] using c2863
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit263, unit211] using c390
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit308, unit291] using c1747
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit290, unit240] using c1739
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg13, unit238, unit290] using c1696
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit289, unit239] using c1689
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit238] using c1682
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg13, unit214, unit264] using c496
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit265, unit163, unit213] using c488
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit237, unit238] using c1636
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, unit214] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit235 : (z 235 = true) := by
    simpa [unit185, unit236, unit237] using c1586
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, unit235] using c1532
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg13, unit217, unit267] using c646
  have unit219 : (z 219 = true) := by
    simpa [unit167, unit218, unit217] using c687
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit285 : (z 285 = true) := by
    simpa [neg13, unit287, unit235] using c1543
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit286, unit236] using c1539
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit285, unit235] using c1489
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c1476
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, unit286] using c1496
  have unit232 : (z 232 = true) := by
    simpa [unit182, unit233, unit234] using c1436
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit232] using c1382
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg13, unit220, unit270] using c796
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit282 : (z 282 = true) := by
    simpa [neg13, unit284, unit232] using c1393
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c1326
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit283, unit181, unit233] using c1388
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c1275
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : (z 223 = true) := by
    simpa [unit171, unit222, unit221] using c887
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit275 : (z 275 = true) := by
    simpa [neg13, unit273, unit223] using c943
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit308, unit274] using c998
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit230, unit178] using c1235
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit231, unit232, unit276, unit282, unit283, neg13] using c3257
  have unit278 : (z 278 = true) := by
    simpa [unit309, unit280, unit228] using c1193
  simpa [unit277, unit276, unit278] using c1092

theorem derive51_3301 (z : ℕ → Bool)
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c3299 : ¬ (z 200 = true) ∨ ¬ (z 252 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c3155 : (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true) ∨ (z 203 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c3167 : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c3300 : (z 300 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ (z 194 = true) ∨ (z 195 = true) ∨ (z 299 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 248 = true) ∨ (z 307 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2440 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 252 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit247 : (z 247 = true) := by
    simpa [neg3] using c3298
  have unit248 : (z 248 = true) := by
    simpa [unit247, neg2] using c2184
  have unit250 : (z 250 = true) := by
    simpa [neg3] using c3290
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit251 : (z 251 = true) := by
    simpa [unit250, neg0] using c2334
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3299
  have unit199 : (z 199 = true) := by
    simpa [neg1, unit200] using c2275
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c2326
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg1, unit199] using c2226
  have unit301 : (z 301 = true) := by
    simpa [unit199, neg2, unit251] using c2288
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c2375
  have unit253 : (z 253 = true) := by
    simpa [unit201, neg0, unit251] using c2387
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg1] using c2175
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit309, neg2, unit301] using c2246
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit253] using c2431
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c2476
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit205 : (z 205 = true) := by
    simpa [unit253, unit204, unit203] using c3155
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit204, unit154, unit205] using c27
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c74
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c125
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit155, unit208] using c3167
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c226
  have unit300 : (z 300 = true) := by
    simpa [unit159, unit158, unit154, unit205, unit194, unit195, unit299, unit253, unit202, unit301, neg0, unit248, neg3] using c3300
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, unit250, unit300] using c2296
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, neg0] using c2393
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit304, neg0] using c2440
  have unit305 : (z 305 = true) := by
    simpa [neg3, unit303, unit253] using c2443
  have unit255 : (z 255 = true) := by
    simpa [unit203, unit254, unit253] using c2487
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit308, unit304] using c2498
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit309, unit255, unit305] using c2546
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit256, unit154, unit255] using c34
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, unit205, unit306] using c42
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit206, unit205] using c82
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  simpa [unit207, unit257, unit258, unit259] using c144

theorem derive51_3302 (z : ℕ → Bool)
    (c3301 : ¬ (z 252 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2290 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c3115 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2537 : (z 204 = true) ∨ (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    : (z 200 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1, neg2, neg3] using c3301
  have unit250 : (z 250 = true) := by
    simpa [neg3] using c3290
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, unit252, unit250] using c2337
  have unit199 : (z 199 = true) := by
    simpa [neg1, neg0] using c2275
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit250, neg2] using c2290
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, unit199] using c2326
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit308] using c3115
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit202 : (z 202 = true) := by
    simpa [unit201, neg0] using c2375
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit253, unit303] using c2446
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit254 : (z 254 = true) := by
    simpa [unit304, unit252, unit202] using c2435
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit253] using c2431
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit255 : (z 255 = true) := by
    simpa [unit203, unit254, unit253] using c2487
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c2476
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit255, unit254] using c2537
  have unit256 : (z 256 = true) := by
    simpa [unit309, unit305, unit255] using c2543
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, unit205, unit306] using c42
  simpa [unit257, unit256] using c3112

theorem derive51_3303 (z : ℕ → Bool)
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3301 : ¬ (z 252 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c3302 : (z 200 = true) ∨ (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit247 : (z 247 = true) := by
    simpa [neg2] using c3298
  have unit250 : (z 250 = true) := by
    simpa [neg2] using c3290
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, neg1, neg2] using c3301
  have unit200 : (z 200 = true) := by
    simpa [neg0, neg1, neg2] using c3302
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, unit250, unit200] using c2281
  have unit251 : (z 251 = true) := by
    simpa [unit199, unit250, neg1] using c2287
  have unit197 : (z 197 = true) := by
    simpa [neg0, unit199] using c2225
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit251, unit250] using c2340
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit251] using c2331
  have unit299 : (z 299 = true) := by
    simpa [unit197, unit247, neg1] using c2188
  have unit300 : (z 300 = true) := by
    simpa [neg2, unit302, unit250] using c2293
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c2376
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit309, neg1, unit299] using c2246
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg2] using c3149
  simpa [unit202, unit201, unit203] using c2425

theorem derive51_3304 (z : ℕ → Bool)
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2967 : ¬ (z 203 = true) ∨ (z 261 = true) ∨ (z 260 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ (z 202 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 218 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    : (z 201 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 200 = true) ∨ (z 252 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit208 : (z 208 = true) := by
    simpa [neg6] using c3165
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg0, neg4] using c2376
  have unit203 : (z 203 = true) := by
    simpa [unit202, neg0] using c2425
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit202, neg5, neg3] using c2436
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg2, unit203, neg3] using c2488
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit254] using c2533
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, neg2, neg1] using c2544
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg6, unit205, neg1] using c42
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg6, unit208, unit258] using c196
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit261 : (z 261 = true) := by
    simpa [unit203, unit260, unit209, unit208, unit207, unit205, unit255, unit202, unit206, unit218] using c2967
  simpa [unit260, unit259, unit261] using c242

theorem derive51_3305 (z : ℕ → Bool)
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3304 : (z 201 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 200 = true) ∨ (z 252 = true) ∨ (z 307 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2379 : (z 150 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2527 : (z 255 = true) ∨ (z 203 = true) ∨ (z 154 = true) ∨ ¬ (z 153 = true))
    (c25 : (z 103 = true) ∨ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 204 = true))
    : (z 254 = true) ∨ (z 149 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) ∨ (z 304 = true) ∨ ¬ (z 200 = true) ∨ (z 252 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit306 : (z 306 = true) := by
    simpa [neg2, neg4] using c2491
  have unit201 : (z 201 = true) := by
    simpa [unit306, neg2, neg3, neg5, neg6, neg7] using c3304
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg0, neg3] using c2484
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg4, neg6, neg0] using c2435
  have unit205 : (z 205 = true) := by
    simpa [unit255, neg0] using c2533
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, neg2, unit306] using c2544
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c2426
  have unit150 : (z 150 = true) := by
    simpa [unit202, unit201, neg5] using c2379
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg7, unit205, unit306] using c42
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg1, unit150, unit201] using c2373
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit151] using c2467
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit257, unit205, unit207] using c86
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit152, unit153, unit204] using c2523
  have unit154 : (z 154 = true) := by
    simpa [unit255, unit203, unit153] using c2527
  simpa [unit103, unit155, unit154, unit204] using c25

theorem derive51_3306 (z : ℕ → Bool)
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c3303 : (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2188 : (z 299 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3304 : (z 201 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 200 = true) ∨ (z 252 = true) ∨ (z 307 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c3305 : (z 254 = true) ∨ (z 149 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true) ∨ (z 304 = true) ∨ ¬ (z 200 = true) ∨ (z 252 = true) ∨ (z 307 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    : ¬ (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit250 : (z 250 = true) := by
    simpa [neg3] using c3290
  have unit247 : (z 247 = true) := by
    simpa [neg3] using c3298
  have unit248 : (z 248 = true) := by
    simpa [unit247, neg2] using c2184
  have unit198 : (z 198 = true) := by
    simpa [neg2, neg3] using c3303
  have unit300 : (z 300 = true) := by
    simpa [unit198, unit248, unit250] using c2238
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, unit250, unit300] using c2296
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg0] using c2276
  have unit197 : (z 197 = true) := by
    simpa [unit198, neg2, unit199] using c2231
  have unit299 : (z 299 = true) := by
    simpa [unit197, unit247, neg2] using c2188
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit309, neg2, unit299] using c2246
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit301, unit199, neg2] using c2288
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg1, unit302, unit303] using c2394
  have unit253 : (z 253 = true) := by
    simpa [neg1, unit251] using c2383
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit201 : (z 201 = true) := by
    simpa [unit306, unit305, unit253, neg0, neg1, neg3] using c3304
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit251, unit199, unit201] using c2330
  have unit254 : (z 254 = true) := by
    simpa [unit149, unit305, unit253, unit304, neg0, neg1, neg3] using c3305
  have unit202 : (z 202 = true) := by
    simpa [neg1, unit253, unit254] using c2436
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg1, neg0, unit202] using c2380
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit253, unit201] using c2432
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit149] using c2367
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit305, unit203, unit253] using c2488
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit201, unit254] using c2732
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit150, unit151, unit202] using c2423
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit152, unit151] using c2468
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit103 : (z 103 = true) := by
    simpa [unit153, unit152] using c2517
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit205, unit103, unit204] using c26
  simpa [unit155, unit205, unit206, unit207] using c84

theorem derive51_3307 (z : ℕ → Bool)
    (c3303 : (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3306 : ¬ (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    : (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit198 : (z 198 = true) := by
    simpa [neg1, neg2] using c3303
  have unit250 : (z 250 = true) := by
    simpa [neg2] using c3290
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg0, neg1, neg2] using c3306
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit200, neg0, unit250] using c2337
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit250, unit198] using c2282
  simpa [unit199, unit251, unit250, neg1] using c2287

theorem derive51_3308 (z : ℕ → Bool)
    (c3307 : (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c3303 : (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2440 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    : ¬ (z 253 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit252 : (z 252 = true) := by
    simpa [neg1, neg2] using c3307
  have unit250 : (z 250 = true) := by
    simpa [neg2] using c3290
  have unit247 : (z 247 = true) := by
    simpa [neg2] using c3298
  have unit248 : (z 248 = true) := by
    simpa [unit247, neg1] using c2184
  have unit198 : (z 198 = true) := by
    simpa [neg1, neg2] using c3303
  have unit300 : (z 300 = true) := by
    simpa [unit198, unit248, unit250] using c2238
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, unit250, unit300] using c2296
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, unit250, unit252] using c2338
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit250, unit198] using c2282
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c2325
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit252] using c2381
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c2426
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, unit252] using c2393
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit252] using c2334
  have unit303 : (z 303 = true) := by
    simpa [unit201, unit251, neg0] using c2388
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg2, neg0, unit303] using c2446
  have unit254 : (z 254 = true) := by
    simpa [neg0, unit304, unit252] using c2440
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit205 : (z 205 = true) := by
    simpa [unit256, unit306] using c3107
  simpa [unit306, unit204, unit254, unit205] using c2538

theorem derive51_3309 (z : ℕ → Bool)
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c3303 : (z 198 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3307 : (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c3308 : ¬ (z 253 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2246 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c3032 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1785 : (z 291 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2814 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 237 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1639 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 238 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c1586 : (z 185 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c698 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 268 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    : ¬ (z 249 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit247 : (z 247 = true) := by
    simpa [neg1] using c3298
  have unit250 : (z 250 = true) := by
    simpa [neg1] using c3290
  have unit208 : (z 208 = true) := by
    simpa [neg1] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit248 : (z 248 = true) := by
    simpa [unit247, neg0] using c2184
  have unit198 : (z 198 = true) := by
    simpa [neg0, neg1] using c3303
  have unit300 : (z 300 = true) := by
    simpa [unit198, unit248, unit250] using c2238
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg1, unit250, unit300] using c2296
  have unit252 : (z 252 = true) := by
    simpa [neg0, neg1] using c3307
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit252] using c2334
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, unit250, unit252] using c2338
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, unit252] using c2393
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit250, unit198] using c2282
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit199, unit198, neg0] using c2232
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c2325
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit252] using c2381
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c2426
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit196, unit195, unit246] using c2082
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, neg1] using c3308
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c2434
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit253, unit252, unit251] using c2390
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c2483
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit253, unit303, unit304] using c2444
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg1] using c3110
  have unit256 : (z 256 = true) := by
    simpa [unit309, unit305, unit255] using c2543
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit256, unit255] using c36
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit203, unit204, unit255] using c2531
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit309, neg0, unit301] using c2246
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, unit204] using c22
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c73
  have unit297 : (z 297 = true) := by
    simpa [neg1, unit299, unit247] using c2143
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, unit208, unit258] using c196
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit207] using c131
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit209 : (z 209 = true) := by
    simpa [unit157, unit208, unit207] using c187
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c176
  have unit159 : (z 159 = true) := by
    simpa [unit157, unit156] using c2896
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit308, unit297] using c2047
  have unit210 : (z 210 = true) := by
    simpa [unit158, unit209, unit208] using c237
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg1, unit244, unit296] using c1996
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit261, unit209] using c290
  have unit262 : (z 262 = true) := by
    simpa [unit309, unit260, unit210] using c293
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, unit243] using c1932
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg1, unit211, unit261] using c346
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit262, unit210] using c340
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit213 : (z 213 = true) := by
    simpa [unit161, unit212, unit211] using c387
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit244, unit195] using c3032
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit265 : (z 265 = true) := by
    simpa [unit309, unit263, unit213] using c443
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit239 : (z 239 = true) := by
    simpa [unit291, unit241, unit189] using c1785
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit190, unit189, unit240] using c1782
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit237 : (z 237 = true) := by
    simpa [unit189, unit190, unit240, unit239] using c2814
  have unit238 : (z 238 = true) := by
    simpa [unit188, unit239, unit240] using c1736
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit190] using c3028
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit309, unit237, unit289] using c1646
  have unit288 : (z 288 = true) := by
    simpa [neg1, unit290, unit238] using c1693
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit216] using c581
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit288, unit238] using c1639
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, unit237] using c1632
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit269 : (z 269 = true) := by
    simpa [neg1, unit267, unit217] using c643
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit235 : (z 235 = true) := by
    simpa [unit185, unit236, unit237] using c1586
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit308, unit268] using c698
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit234 : (z 234 = true) := by
    simpa [unit184, unit235, unit236] using c1536
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit184, unit183, unit234] using c1482
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, unit219] using c731
  have unit284 : (z 284 = true) := by
    simpa [unit309, unit286, unit234] using c1493
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit285, unit235] using c1489
  have unit232 : (z 232 = true) := by
    simpa [unit182, unit233, unit234] using c1436
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg1, unit220, unit270] using c796
  have unit221 : (z 221 = true) := by
    simpa [unit169, unit220, unit219] using c787
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit308, unit285] using c1447
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg1, unit232, unit284] using c1396
  have unit231 : (z 231 = true) := by
    simpa [unit181, unit232, unit233] using c1386
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit282, unit180, unit232] using c1338
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit181, unit180, unit231] using c1332
  have unit274 : (z 274 = true) := by
    simpa [unit309, unit272, unit222] using c893
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c1276
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c1225
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg1, unit223, unit273] using c946
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit309, unit228, unit280] using c1196
  have unit227 : (z 227 = true) := by
    simpa [unit279, unit229, unit177] using c1185
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit178, unit177, unit228] using c1182
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg1, unit276, unit278] using c1093
  simpa [unit176, unit226, unit227, unit228] using c1136

theorem derive51_3310 (z : ℕ → Bool)
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3309 : ¬ (z 249 = true) ∨ (z 307 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c3298 : (z 247 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2286 : (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c3115 : (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c3167 : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c698 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 268 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1447 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 285 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1389 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 233 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1239 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 230 = true))
    (c1043 : (z 309 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 225 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    : ¬ (z 252 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit250 : (z 250 = true) := by
    simpa [neg1] using c3290
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1] using c3309
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit247 : (z 247 = true) := by
    simpa [neg1] using c3298
  have unit208 : (z 208 = true) := by
    simpa [neg1] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit251 : (z 251 = true) := by
    simpa [unit250, neg0] using c2334
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit250, unit251] using c2289
  have unit199 : (z 199 = true) := by
    simpa [unit249, unit250, unit251] using c2286
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit308] using c3115
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit308] using c3116
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, unit250, neg0] using c2338
  have unit304 : (z 304 = true) := by
    simpa [unit309, unit302, neg0] using c2393
  have unit297 : (z 297 = true) := by
    simpa [neg1, unit299, unit247] using c2143
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit303, unit251] using c2390
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit199, unit250] using c2282
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c2326
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, unit253, unit303] using c2446
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c2375
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit253] using c2431
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit205 : (z 205 = true) := by
    simpa [unit256, unit306] using c3107
  have unit257 : (z 257 = true) := by
    simpa [neg1, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c2476
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, unit208, unit258] using c196
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit245 : (z 245 = true) := by
    simpa [unit195, unit246, unit247] using c2086
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit308, unit297] using c2047
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit204, unit154, unit205] using c27
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c74
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg1, unit244, unit296] using c1996
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit244] using c1982
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c125
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit155, unit208] using c3167
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c226
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit259, unit157, unit207] using c188
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit241 : (z 241 = true) := by
    simpa [unit191, unit242, unit243] using c1886
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit209, unit208] using c234
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit291 : (z 291 = true) := by
    simpa [neg1, unit293, unit241] using c1843
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit210, unit160] using c335
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg1, unit211, unit261] using c346
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit239 : (z 239 = true) := by
    simpa [unit189, unit240, unit241] using c1786
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit161, unit212, unit211] using c387
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit238 : (z 238 = true) := by
    simpa [unit188, unit239, unit240] using c1736
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit265 : (z 265 = true) := by
    simpa [unit309, unit263, unit213] using c443
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit288 : (z 288 = true) := by
    simpa [neg1, unit290, unit238] using c1693
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit238] using c1682
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit289, unit187, unit239] using c1688
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg1, unit214, unit264] using c496
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit216 : (z 216 = true) := by
    simpa [unit164, unit215, unit214] using c537
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit217 : (z 217 = true) := by
    simpa [unit165, unit216, unit215] using c587
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit268, unit216] using c640
  have unit269 : (z 269 = true) := by
    simpa [neg1, unit267, unit217] using c643
  have unit219 : (z 219 = true) := by
    simpa [unit167, unit218, unit217] using c687
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, unit235] using c1532
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit236, unit184] using c1535
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit308, unit268] using c698
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit233 : (z 233 = true) := by
    simpa [unit183, unit234, unit235] using c1486
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c1476
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit284 : (z 284 = true) := by
    simpa [unit309, unit286, unit234] using c1493
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg1, unit220, unit270] using c796
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit271, unit169, unit219] using c788
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit284, unit234] using c1439
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit232] using c1382
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit308, unit285] using c1447
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg1, unit232, unit284] using c1396
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c1326
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit283, unit233] using c1389
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit222, unit172] using c935
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit230 : (z 230 = true) := by
    simpa [unit180, unit231, unit232] using c1336
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit171, unit172, unit223] using c931
  have unit229 : (z 229 = true) := by
    simpa [unit179, unit230, unit231] using c1286
  have unit225 : (z 225 = true) := by
    simpa [unit173, unit224, unit223] using c987
  have unit279 : (z 279 = true) := by
    simpa [neg1, unit281, unit229] using c1243
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit280, unit230] using c1239
  have unit277 : (z 277 = true) := by
    simpa [unit309, unit275, unit225] using c1043
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit309, unit228, unit280] using c1196
  simpa [unit278, unit277, unit279] using c1142

theorem derive51_3311 (z : ℕ → Bool)
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c3309 : ¬ (z 249 = true) ∨ (z 307 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2836 : ¬ (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 202 = true) ∨ (z 203 = true) ∨ ¬ (z 153 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    : (z 204 = true) ∨ ¬ (z 251 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2] using c3310
  have unit250 : (z 250 = true) := by
    simpa [neg2] using c3290
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, neg1, unit250] using c2340
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2] using c3309
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit250, neg1] using c2289
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, neg1] using c2384
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit300 : (z 300 = true) := by
    simpa [neg2, unit302, unit250] using c2293
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg2] using c3149
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit203, unit253, unit254] using c2486
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit208 : (z 208 = true) := by
    simpa [neg2] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg2, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit200 : (z 200 = true) := by
    simpa [unit252, neg1, unit250] using c2337
  have unit202 : (z 202 = true) := by
    simpa [unit203, neg0] using c2475
  have unit154 : (z 154 = true) := by
    simpa [neg0, unit203] using c2525
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit200, unit252, unit202, unit203] using c2836
  have unit103 : (z 103 = true) := by
    simpa [neg0, unit154, unit155] using c24
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit153, unit103, unit154] using c19
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit104, unit103] using c66
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c117
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, unit157] using c173
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c218
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c267
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit160 : (z 160 = true) := by
    simpa [unit108, unit159, unit158] using c279
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit211, unit109, unit159] using c330
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit160] using c323
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit162, unit112] using c477
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  simpa [unit266, unit214, unit216, unit164] using c535

theorem derive51_3312 (z : ℕ → Bool)
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3309 : ¬ (z 249 = true) ∨ (z 307 = true))
    (c3290 : (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3311 : (z 204 = true) ∨ ¬ (z 251 = true) ∨ (z 307 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c479 : (z 112 = true) ∨ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 251 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1] using c3310
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1] using c3309
  have unit250 : (z 250 = true) := by
    simpa [neg1] using c3290
  have unit208 : (z 208 = true) := by
    simpa [neg1] using c3165
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, neg0, unit250] using c2340
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit249, unit250, neg0] using c2289
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, neg0] using c2384
  have unit300 : (z 300 = true) := by
    simpa [neg1, unit302, unit250] using c2293
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c2341
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c2433
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg1] using c3149
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit203, unit253, unit254] using c2486
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, unit254] using c2534
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit305, unit306] using c2544
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit204 : (z 204 = true) := by
    simpa [neg0, neg1] using c3311
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit205, unit204, unit155] using c26
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit153 : (z 153 = true) := by
    simpa [unit203, unit204, unit154] using c2528
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit153] using c14
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit156] using c123
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit161, unit111] using c427
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  simpa [unit112, unit164, unit163, unit162] using c479

theorem derive51_3313 (z : ℕ → Bool)
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    : ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit206 : (z 206 = true) := by
    simpa [neg1, neg0] using c82
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2, neg1, unit206] using c35
  have unit154 : (z 154 = true) := by
    simpa [neg2, neg1, unit206] using c32
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit155 : (z 155 = true) := by
    simpa [unit154, neg1, neg3] using c28
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg4, neg0, unit259] using c146
  simpa [unit257, unit155, neg1, neg0] using c86

theorem derive51_3314 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 256 = true) ∨ (z 207 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0] using c2558
  have unit257 : (z 257 = true) := by
    simpa [neg0] using c3112
  have unit258 : (z 258 = true) := by
    simpa [unit257, neg2, neg0] using c96
  simpa [neg1, unit259, unit258, unit257] using c145

theorem derive51_3315 (z : ℕ → Bool)
    (c3314 : ¬ (z 256 = true) ∨ (z 207 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    : (z 207 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, neg1] using c3314
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit257 : (z 257 = true) := by
    simpa [neg0, unit258, unit259] using c144
  simpa [unit259, unit257, neg1] using c3162

theorem derive51_3316 (z : ℕ → Bool)
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3312 : ¬ (z 251 = true) ∨ (z 307 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c3114 : ¬ (z 305 = true) ∨ (z 304 = true) ∨ ¬ (z 308 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2] using c3310
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg2] using c3312
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit305 : (z 305 = true) := by
    simpa [unit309, neg1, neg0] using c2543
  have unit254 : (z 254 = true) := by
    simpa [unit253, neg0] using c2484
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit308] using c3114
  simpa [unit252, unit253, unit304, unit254] using c2439

theorem derive51_3317 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3312 : ¬ (z 251 = true) ∨ (z 307 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3316 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 307 = true))
    (c3313 : ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 309 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2730 : ¬ (z 104 = true) ∨ ¬ (z 159 = true) ∨ (z 103 = true) ∨ ¬ (z 155 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit207 : (z 207 = true) := by
    simpa [unit308] using c3315
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2] using c3310
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg2] using c3312
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit208 : (z 208 = true) := by
    simpa [neg2] using c3165
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit308] using c46
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg0] using c2745
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg2, unit208, unit258] using c196
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, neg0] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, neg2] using c3316
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit207, unit255, neg1, unit309] using c3313
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit203 : (z 203 = true) := by
    simpa [unit255, unit254, unit253] using c2487
  have unit154 : (z 154 = true) := by
    simpa [neg1, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit205, neg1, unit155] using c26
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit255, unit203, unit154] using c2530
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit153] using c13
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit161 : (z 161 = true) := by
    simpa [unit104, unit159, unit103, unit155, unit158] using c2730
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c326
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit212, unit160] using c382
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit211, unit161] using c385
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, neg0, unit211, unit214] using c3096
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  simpa [unit215, unit214, unit216] using c533

theorem derive51_3318 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3312 : ¬ (z 251 = true) ∨ (z 307 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3317 : ¬ (z 259 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c143 : (z 309 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 207 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    : ¬ (z 204 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit207 : (z 207 = true) := by
    simpa [unit308] using c3315
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1] using c3310
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg1] using c3312
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg1] using c3317
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit309, unit259, unit207] using c143
  have unit206 : (z 206 = true) := by
    simpa [unit257, unit207, neg1] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, unit205, unit257] using c42
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit255] using c2484
  simpa [unit306, neg0, unit254, unit205] using c2538

theorem derive51_3319 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3312 : ¬ (z 251 = true) ∨ (z 307 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c143 : (z 309 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 207 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    : (z 259 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit207 : (z 207 = true) := by
    simpa [unit308] using c3315
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1] using c3310
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg1] using c3312
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit308] using c46
  have unit256 : (z 256 = true) := by
    simpa [neg0] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit309, neg0, unit207] using c143
  have unit206 : (z 206 = true) := by
    simpa [unit257, unit207, neg1] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, unit205, unit257] using c42
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit255] using c2484
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  simpa [unit252, unit253, unit304, unit254] using c2439

theorem derive51_3320 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3319 : (z 259 = true) ∨ (z 307 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3316 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 307 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3318 : ¬ (z 204 = true) ∨ (z 307 = true))
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    : ¬ (z 205 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : (z 308 = true) := by
    simpa [neg1] using c3104
  have unit259 : (z 259 = true) := by
    simpa [neg1] using c3319
  have unit306 : (z 306 = true) := by
    simpa [unit259, unit308] using c2561
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, neg1] using c3316
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit208 : (z 208 = true) := by
    simpa [neg1] using c3165
  have unit207 : (z 207 = true) := by
    simpa [unit308] using c3315
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg1] using c3318
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1] using c3310
  have unit154 : (z 154 = true) := by
    simpa [unit255, neg0, unit206] using c32
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, neg0] using c2534
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit304, unit252, unit254] using c2435
  simpa [unit203, unit202, unit204] using c2475

theorem derive51_3321 (z : ℕ → Bool)
    (c3310 : ¬ (z 252 = true) ∨ (z 307 = true))
    (c3312 : ¬ (z 251 = true) ∨ (z 307 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3318 : ¬ (z 204 = true) ∨ (z 307 = true))
    (c3319 : (z 259 = true) ∨ (z 307 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3316 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 307 = true))
    (c3320 : ¬ (z 205 = true) ∨ (z 307 = true))
    (c3155 : (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true) ∨ (z 203 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    : (z 307 = true) := by
  by_contra negated
  have unit252 : ¬ (z 252 = true) := by
    simpa [negated] using c3310
  have unit251 : ¬ (z 251 = true) := by
    simpa [negated] using c3312
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c2383
  have unit204 : ¬ (z 204 = true) := by
    simpa [negated] using c3318
  have unit259 : (z 259 = true) := by
    simpa [negated] using c3319
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, negated] using c3316
  have unit205 : ¬ (z 205 = true) := by
    simpa [negated] using c3320
  have unit203 : (z 203 = true) := by
    simpa [unit205, unit253, unit204] using c3155
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit254] using c2482
  simpa [unit202, unit252, unit253, unit254] using c2436

theorem derive51_3322 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c3114 : ¬ (z 305 = true) ∨ (z 304 = true) ∨ ¬ (z 308 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2297 : (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 302 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c3273 : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c1697 : (z 288 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 290 = true))
    (c1740 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c2806 : ¬ (z 289 = true) ∨ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2810 : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c2819 : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c895 : (z 222 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    (c1644 : (z 237 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c948 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 273 = true))
    (c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1440 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    : ¬ (z 203 = true) ∨ (z 204 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit254 : (z 254 = true) := by
    simpa [neg4, neg5] using c2533
  have unit206 : (z 206 = true) := by
    simpa [neg5, neg4] using c29
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, neg1, unit254] using c2732
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg1, neg0, unit254] using c2482
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit202, neg3, unit254] using c2436
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit253] using c2383
  have unit305 : (z 305 = true) := by
    simpa [unit253, neg4, neg0] using c2485
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit201, unit200, unit251] using c2332
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit305, neg2] using c3114
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg2, unit305] using c2442
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c98
  have unit306 : (z 306 = true) := by
    simpa [unit308, neg2, unit254] using c2493
  have unit301 : (z 301 = true) := by
    simpa [unit308, unit303, unit251] using c2343
  have unit302 : (z 302 = true) := by
    simpa [unit303, neg2] using c2391
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit256 : (z 256 = true) := by
    simpa [neg4, unit306, unit305] using c2545
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit307, unit302] using c2297
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg3, unit251, unit302] using c2340
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg5, unit206, unit257] using c87
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : (z 299 = true) := by
    simpa [unit249, unit300, unit301] using c2244
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, unit206] using c134
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c183
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit260] using c239
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, unit250, unit300] using c3273
  have unit261 : (z 261 = true) := by
    simpa [unit308, unit259, unit209] using c243
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, unit197] using c3292
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit262 : (z 262 = true) := by
    simpa [unit210, unit261, unit260] using c295
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit263 : (z 263 = true) := by
    simpa [unit211, unit262, unit261] using c345
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit308, unit212, unit262] using c396
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit294 : (z 294 = true) := by
    simpa [unit244, unit295, unit296] using c1994
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit267 : (z 267 = true) := by
    simpa [unit308, unit265, unit215] using c543
  have unit293 : (z 293 = true) := by
    simpa [unit243, unit294, unit295] using c1944
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit268 : (z 268 = true) := by
    simpa [unit216, unit267, unit266] using c595
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit243, unit242, unit293] using c1890
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit192, unit191, unit242] using c1882
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit307, unit267] using c648
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit269] using c689
  have unit289 : (z 289 = true) := by
    simpa [unit308, unit291, unit239] using c1743
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit239] using c1732
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit307, unit290] using c1697
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit240, unit239, unit290] using c1740
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit283 : (z 283 = true) := by
    simpa [unit289, unit240, unit288, unit239, unit308, unit307] using c2806
  have unit282 : (z 282 = true) := by
    simpa [unit240, unit288, unit239, unit242, unit300, unit309, unit308, unit307] using c2810
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit239, unit187] using c2819
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit274 : (z 274 = true) := by
    simpa [unit222, unit273, unit272] using c895
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit307, unit282] using c1398
  have unit287 : (z 287 = true) := by
    simpa [unit237, unit288, unit289] using c1644
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit307, unit273] using c948
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit237, unit236, unit287] using c1590
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit308, unit224, unit274] using c996
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit234, unit233, unit284] using c1440
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit280 : (z 280 = true) := by
    simpa [unit228, unit279, unit278] using c1195
  simpa [unit308, unit230, unit280, unit282] using c1296

theorem derive51_3323 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c3156 : (z 257 = true) ∨ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 154 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c2297 : (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 302 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c3273 : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c895 : (z 222 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c948 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 273 = true))
    (c1697 : (z 288 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 290 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c2810 : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    : (z 207 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 154 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 206 = true) ∨ (z 255 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg6] using c134
  have unit209 : (z 209 = true) := by
    simpa [unit208, neg0] using c183
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg0] using c3315
  have unit257 : (z 257 = true) := by
    simpa [neg7, unit208, neg2] using c3156
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c98
  have unit306 : (z 306 = true) := by
    simpa [unit308, neg3, neg5] using c2493
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [neg7, unit306, unit256] using c2544
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, neg6, unit256] using c94
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg3, unit305] using c2442
  have unit261 : (z 261 = true) := by
    simpa [unit308, unit259, unit209] using c243
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c191
  have unit301 : (z 301 = true) := by
    simpa [unit308, unit303, neg1] using c2343
  have unit302 : (z 302 = true) := by
    simpa [unit303, neg3] using c2391
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit260] using c239
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit307, unit302] using c2297
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg4, neg1, unit302] using c2340
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit262 : (z 262 = true) := by
    simpa [unit210, unit261, unit260] using c295
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, neg1] using c2284
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit263 : (z 263 = true) := by
    simpa [unit211, unit262, unit261] using c345
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : (z 299 = true) := by
    simpa [unit249, unit300, unit301] using c2244
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit308, unit212, unit262] using c396
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, unit250, unit300] using c3273
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit267 : (z 267 = true) := by
    simpa [unit308, unit265, unit215] using c543
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit268 : (z 268 = true) := by
    simpa [unit216, unit267, unit266] using c595
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit307, unit267] using c648
  have unit294 : (z 294 = true) := by
    simpa [unit244, unit295, unit296] using c1994
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit269] using c689
  have unit293 : (z 293 = true) := by
    simpa [unit243, unit294, unit295] using c1944
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit243, unit242, unit293] using c1890
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit274 : (z 274 = true) := by
    simpa [unit222, unit273, unit272] using c895
  have unit289 : (z 289 = true) := by
    simpa [unit308, unit291, unit239] using c1743
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit307, unit273] using c948
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit307, unit290] using c1697
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit308, unit224, unit274] using c996
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit282 : (z 282 = true) := by
    simpa [unit240, unit288, unit239, unit242, unit300, unit309, unit308, unit307] using c2810
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit280 : (z 280 = true) := by
    simpa [unit228, unit279, unit278] using c1195
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  simpa [unit308, unit230, unit280, unit282] using c1296

theorem derive51_3324 (z : ℕ → Bool)
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg0, neg2] using c484
  simpa [unit215, neg0, neg1] using c533

theorem derive51_3325 (z : ℕ → Bool)
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    : (z 216 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit213 : (z 213 = true) := by
    simpa [neg2, neg4] using c383
  have unit214 : (z 214 = true) := by
    simpa [neg0, unit213] using c3324
  have unit162 : (z 162 = true) := by
    simpa [neg2, unit213, unit214] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg0, neg1, unit214] using c540
  have unit161 : (z 161 = true) := by
    simpa [neg3, unit162] using c376
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg2, neg3, unit162] using c380
  have unit217 : (z 217 = true) := by
    simpa [neg0, unit215] using c583
  have unit163 : (z 163 = true) := by
    simpa [unit215, unit214, unit213] using c487
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg4, neg5, unit161] using c330
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit166 : (z 166 = true) := by
    simpa [neg0, unit217, neg6] using c636
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit214, unit162] using c482
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg0, unit164, unit166] using c580
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  simpa [unit113, unit112, unit114] using c517

theorem derive51_3326 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c3322 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3323 : (z 207 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 154 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 206 = true) ∨ (z 255 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c3156 : (z 257 = true) ∨ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c2503 : (z 305 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c3325 : (z 216 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 218 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : (z 204 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit254 : (z 254 = true) := by
    simpa [neg3, neg4] using c2533
  have unit206 : (z 206 = true) := by
    simpa [neg4, neg3] using c29
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3322
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, neg3, unit254] using c2487
  have unit154 : (z 154 = true) := by
    simpa [neg0, unit203] using c2525
  have unit251 : (z 251 = true) := by
    simpa [neg2, unit253] using c2383
  have unit207 : (z 207 = true) := by
    simpa [unit251, unit154, neg1, neg2, unit254, unit206, neg3] using c3323
  have unit155 : (z 155 = true) := by
    simpa [neg4, unit206, unit207] using c84
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg4, unit206, unit207] using c87
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit208 : (z 208 = true) := by
    simpa [unit257, neg3, unit154] using c3156
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit256, unit306] using c2545
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit257, unit258, unit259] using c147
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit307, unit258] using c198
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit305, unit309, unit307] using c2503
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit260, unit208] using c240
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit210, unit158] using c282
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit216 : (z 216 = true) := by
    simpa [unit266, unit212, unit160, unit211, unit159, unit218] using c3325
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit309, unit216, unit266] using c596
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit218, unit268, unit264, unit212] using c2627
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit215] using c484
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit265, unit213, unit215] using c488
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit213, unit214] using c436
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit213] using c432
  simpa [unit161, unit160, unit162] using c376

theorem derive51_3327 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit209 : (z 209 = true) := by
    simpa [neg7, neg0] using c3059
  have unit260 : (z 260 = true) := by
    simpa [neg0, unit307, unit258] using c198
  have unit208 : (z 208 = true) := by
    simpa [neg2, unit209, neg0, unit258] using c2724
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0, unit209] using c189
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg3, neg2, unit209] using c290
  have unit159 : (z 159 = true) := by
    simpa [neg3, neg2, unit209] using c287
  have unit155 : (z 155 = true) := by
    simpa [neg8, neg7, unit207] using c84
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg8, neg7, unit207] using c87
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit154 : (z 154 = true) := by
    simpa [neg6, unit155] using c22
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg7, unit154] using c80
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit257, unit258, neg0] using c147
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, neg5, unit263] using c446
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit265, neg5, neg4] using c488
  have unit160 : (z 160 = true) := by
    simpa [unit159, neg2, unit158] using c282
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, neg1, neg5] using c432
  simpa [unit161, unit160, neg1] using c376

theorem derive51_3328 (z : ℕ → Bool)
    (c3327 : ¬ (z 259 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    : ¬ (z 162 = true) ∨ ¬ (z 210 = true) ∨ (z 205 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg2] using c3327
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg2, neg7, unit257] using c87
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, neg7] using c134
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c183
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit207] using c3315
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg3, neg1, unit209] using c290
  simpa [unit308, unit259, unit261, unit209] using c243

theorem derive51_3329 (z : ℕ → Bool)
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c3328 : ¬ (z 162 = true) ∨ ¬ (z 210 = true) ∨ (z 205 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    : (z 212 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit210 : (z 210 = true) := by
    simpa [neg1, neg0] using c333
  have unit162 : (z 162 = true) := by
    simpa [neg0, neg4, neg3] using c436
  simpa [unit162, unit210, neg7, neg1, neg2, neg4, neg5, neg6] using c3328

theorem derive51_3330 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c447 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 265 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c150 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 162 = true) ∨ ¬ (z 161 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg4, neg6] using c438
  have unit163 : (z 163 = true) := by
    simpa [neg0, neg7, neg1] using c432
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg2, unit264] using c392
  have unit265 : (z 265 = true) := by
    simpa [unit163, neg7, neg5] using c488
  have unit261 : (z 261 = true) := by
    simpa [unit262, neg2] using c341
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, unit264, unit265] using c447
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg3, unit262, unit261] using c295
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit309, unit307] using c150
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit260, unit261] using c242
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c191
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  simpa [unit308, neg8, unit256, unit258] using c94

theorem derive51_3331 (z : ℕ → Bool)
    (c3329 : (z 212 = true) ∨ (z 211 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3330 : ¬ (z 162 = true) ∨ ¬ (z 161 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 206 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    : (z 211 = true) ∨ ¬ (z 215 = true) ∨ (z 205 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit212 : (z 212 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg2] using c3329
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, unit212] using c334
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg0, unit212, neg4] using c389
  have unit161 : (z 161 = true) := by
    simpa [neg0, unit212, neg4] using c386
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg0] using c283
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit263, unit210, unit212, neg1, neg3, neg4, neg6] using c3330
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit212] using c382
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit162] using c2859
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c275
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit209] using c232
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c176
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c125
  have unit154 : (z 154 = true) := by
    simpa [neg5, unit155] using c22
  simpa [unit156, unit155, neg6, unit154] using c80

theorem derive51_3332 (z : ℕ → Bool)
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, neg1] using c284
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg0] using c233
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit209, neg2] using c3059
  have unit207 : (z 207 = true) := by
    simpa [neg2, unit208] using c134
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, neg2, unit207] using c87
  simpa [unit257, unit256] using c3112

theorem derive51_3333 (z : ℕ → Bool)
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, neg2] using c3059
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg1] using c234
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0] using c183
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  simpa [neg3, neg2, unit257, unit207] using c87

theorem derive51_3334 (z : ℕ → Bool)
    (c3333 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    : (z 259 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2, neg3] using c3333
  have unit256 : (z 256 = true) := by
    simpa [neg0] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg3, neg2, unit257] using c87
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, neg2] using c134
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit207, neg0, unit257] using c145
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit208, unit209, neg1] using c239
  simpa [neg0, unit258, unit260] using c191

theorem derive51_3335 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3332 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3333 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3334 : (z 259 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c101 : (z 257 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    : ¬ (z 211 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit210 : (z 210 = true) := by
    simpa [neg0, neg2, neg3] using c3332
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg2, neg3] using c3333
  have unit259 : (z 259 = true) := by
    simpa [unit210, neg2, neg3] using c3334
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit208 : (z 208 = true) := by
    simpa [unit210, unit209, unit259, unit258] using c2724
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit259, unit209] using c189
  have unit155 : (z 155 = true) := by
    simpa [neg3, neg2, unit207] using c84
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, neg2, unit207] using c87
  have unit154 : (z 154 = true) := by
    simpa [neg1, unit155] using c22
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit257, unit258, unit259] using c147
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit257, unit309, unit307] using c101
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg2, unit154] using c80
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, neg0] using c288
  simpa [unit159, unit158, unit209, unit157] using c232

theorem derive51_3336 (z : ℕ → Bool)
    (c3335 : ¬ (z 211 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c3331 : (z 211 = true) ∨ ¬ (z 215 = true) ∨ (z 205 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg3, neg4] using c3335
  have unit214 : (z 214 = true) := by
    simpa [neg1, neg0] using c484
  simpa [unit211, neg0, neg4, unit214, neg1, neg2, neg3] using c3331

theorem derive51_3337 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c3333 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3334 : (z 259 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    : (z 212 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit210 : (z 210 = true) := by
    simpa [neg4, neg0] using c333
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg5, neg6] using c3333
  have unit259 : (z 259 = true) := by
    simpa [unit210, neg5, neg6] using c3334
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg4, unit210, unit209] using c290
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit307, unit258] using c198
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit261, unit260, unit259] using c248
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit217 : (z 217 = true) := by
    simpa [neg1, unit218] using c634
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c98
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, neg3, unit263] using c446
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, unit262, unit263] using c394
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg2, neg1, unit217] using c589
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit268 : (z 268 = true) := by
    simpa [neg1, unit218, neg2, unit264, neg0] using c2627
  simpa [unit267, unit266, unit268] using c592

theorem derive51_3338 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c3337 : (z 212 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    : ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg0] using c534
  have unit212 : (z 212 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3337
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg3, unit212] using c334
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg3, unit212, neg2] using c389
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, neg2, unit212] using c440
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg3] using c283
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c391
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit263, unit262, unit307] using c348
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c241
  simpa [unit260, unit209, unit261, unit259, neg3, unit214, neg0] using c3096

theorem derive51_3339 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c353 : (z 262 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2562 : ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 309 = true) ∨ (z 262 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit308 : (z 308 = true) := by
    simpa [neg1, unit307, neg0] using c353
  simpa [unit307, unit308, neg0] using c2562

theorem derive51_3340 (z : ℕ → Bool)
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c3339 : ¬ (z 309 = true) ∨ (z 262 = true))
    : (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg1] using c441
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1, neg2] using c443
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg0, unit264] using c392
  simpa [unit309, unit262] using c3339

theorem derive51_3341 (z : ℕ → Bool)
    (c3338 : ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c3340 : (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c3333 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3334 : (z 259 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c3325 : (z 216 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 218 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    : (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 205 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg2] using c3338
  have unit214 : (z 214 = true) := by
    simpa [neg0, unit216] using c533
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg0, unit214, neg1] using c490
  have unit163 : (z 163 = true) := by
    simpa [neg0, unit214, neg1] using c487
  have unit263 : (z 263 = true) := by
    simpa [unit265, neg1] using c3340
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg3, unit263, neg1] using c389
  have unit210 : (z 210 = true) := by
    simpa [neg3, unit212] using c333
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, neg1, unit214] using c439
  have unit162 : (z 162 = true) := by
    simpa [unit212, neg1, unit214] using c436
  have unit209 : (z 209 = true) := by
    simpa [unit210, neg4, neg2] using c3333
  have unit259 : (z 259 = true) := by
    simpa [unit210, neg4, neg2] using c3334
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit161 : (z 161 = true) := by
    simpa [unit162, neg1, unit163] using c431
  have unit159 : (z 159 = true) := by
    simpa [neg3, unit210, unit209] using c287
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit216, unit266, unit212, neg3, unit159, unit218] using c3325
  simpa [unit160, unit159, unit161] using c326

theorem derive51_3342 (z : ℕ → Bool)
    (c3335 : ¬ (z 211 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3336 : ¬ (z 215 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3341 : (z 215 = true) ∨ ¬ (z 213 = true) ∨ (z 205 = true) ∨ (z 211 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1, neg2, neg3] using c3335
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3336
  simpa [unit215, neg0, neg3, unit211, neg2] using c3341

theorem derive51_3343 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    : ¬ (z 259 = true) ∨ (z 265 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2744
  have unit208 : (z 208 = true) := by
    simpa [neg1, neg0] using c2886
  have unit260 : (z 260 = true) := by
    simpa [neg0, unit307, unit258] using c198
  simpa [neg3, neg2, unit260, unit208] using c240

theorem derive51_3344 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c3326 : (z 204 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c3342 : ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3335 : ¬ (z 211 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c3343 : ¬ (z 259 = true) ∨ (z 265 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c3315 : (z 207 = true) ∨ ¬ (z 308 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2244 : (z 249 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c3273 : ¬ (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 250 = true) ∨ ¬ (z 300 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c895 : (z 222 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c948 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 273 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c1994 : (z 244 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1944 : (z 243 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1743 : (z 308 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 239 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c2810 : (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1697 : (z 288 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 290 = true))
    : (z 265 = true) ∨ (z 264 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa [neg5, neg4] using c29
  have unit204 : (z 204 = true) := by
    simpa [neg2, neg3, neg4, neg5] using c3326
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit204, unit206, neg5] using c3342
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit204, unit206, neg5] using c3335
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit213] using c383
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c334
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c283
  have unit254 : (z 254 = true) := by
    simpa [neg4, neg5] using c2533
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg1] using c491
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit216] using c633
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit209, unit210] using c3343
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg5, unit206, unit257] using c87
  have unit305 : (z 305 = true) := by
    simpa [neg4, unit306, unit256] using c2544
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit207] using c3315
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg2, unit305] using c2442
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit254, unit305] using c2490
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c98
  have unit267 : (z 267 = true) := by
    simpa [unit308, neg0, unit215] using c543
  have unit302 : (z 302 = true) := by
    simpa [unit303, neg2] using c2391
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit253] using c2383
  have unit268 : (z 268 = true) := by
    simpa [unit216, unit267, unit266] using c595
  have unit269 : (z 269 = true) := by
    simpa [unit217, unit268, unit267] using c645
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg3, unit251, unit302] using c2340
  have unit301 : (z 301 = true) := by
    simpa [unit308, unit303, unit251] using c2343
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit269] using c689
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit300 : (z 300 = true) := by
    simpa [unit250, unit301, unit302] using c2294
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : (z 299 = true) := by
    simpa [unit249, unit300, unit301] using c2244
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, unit250, unit300] using c3273
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit274 : (z 274 = true) := by
    simpa [unit222, unit273, unit272] using c895
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit307, unit273] using c948
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit308, unit224, unit274] using c996
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit294 : (z 294 = true) := by
    simpa [unit244, unit295, unit296] using c1994
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit293 : (z 293 = true) := by
    simpa [unit243, unit294, unit295] using c1944
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit243, unit242, unit293] using c1890
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit280 : (z 280 = true) := by
    simpa [unit228, unit279, unit278] using c1195
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit308, unit230, unit280] using c1296
  have unit289 : (z 289 = true) := by
    simpa [unit308, unit291, unit239] using c1743
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit240, unit239, unit282, unit242, unit300, unit309, unit308, unit307] using c2810
  simpa [unit288, unit289, unit307, unit290] using c1697

theorem derive51_3345 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    : (z 260 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg0, neg1, unit307] using c198
  simpa [neg1, unit258] using c2744

theorem derive51_3346 (z : ℕ → Bool)
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c3345 : (z 260 = true) ∨ ¬ (z 259 = true))
    : (z 260 = true) ∨ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit259 : (z 259 = true) := by
    simpa [neg0, neg1] using c241
  simpa [neg0, unit259] using c3345

theorem derive51_3347 (z : ℕ → Bool)
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3346 : (z 260 = true) ∨ (z 261 = true))
    : (z 261 = true) ∨ ¬ (z 262 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, neg1] using c292
  simpa [unit260, neg0] using c3346

theorem derive51_3348 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true))
    (c3347 : (z 261 = true) ∨ ¬ (z 262 = true))
    : ¬ (z 262 = true) ∨ (z 263 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg1, neg0, unit307] using c348
  simpa [unit261, neg0] using c3347

theorem derive51_3349 (z : ℕ → Bool)
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c3348 : ¬ (z 262 = true) ∨ (z 263 = true))
    : (z 263 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit262 : (z 262 = true) := by
    simpa [neg0, neg1] using c391
  simpa [unit262, neg0] using c3348

theorem derive51_3350 (z : ℕ → Bool)
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c3349 : (z 263 = true) ∨ (z 264 = true))
    : ¬ (z 265 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg1, neg0] using c442
  simpa [unit263, neg1] using c3349

theorem derive51_3351 (z : ℕ → Bool)
    (c3344 : (z 265 = true) ∨ (z 264 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    : (z 264 = true) ∨ (z 304 = true) ∨ (z 205 = true) ∨ (z 252 = true) ∨ (z 255 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit265 : (z 265 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg2] using c3344
  simpa [unit265, neg0] using c3350

theorem derive51_3352 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c150 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2562 : ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 308 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : (z 309 = true) := by
    simpa [negated, unit307] using c150
  simpa [unit307, negated, unit309] using c2562

theorem derive51_3353 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c98 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 309 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  simpa [unit308, unit307, negated] using c98
