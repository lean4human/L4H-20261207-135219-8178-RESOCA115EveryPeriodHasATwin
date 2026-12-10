import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3147 (z : ℕ → Bool)
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    : ¬ (z 178 = true) ∨ (z 179 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit121 : (z 121 = true) := by
    simpa [neg1, neg0, neg3] using c329
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg2, neg4, neg0] using c280
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c268
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c217
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, neg5] using c174
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c118
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  simpa [unit116, unit115, neg7, neg6] using c20

theorem derive57_3148 (z : ℕ → Bool)
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c3095 : ¬ (z 244 = true) ∨ (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    : ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ (z 241 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, neg4, neg0] using c840
  simpa [neg0, neg2, unit302, neg1, neg6, neg5, neg4] using c3095

theorem derive57_3149 (z : ℕ → Bool)
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3148 : ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ (z 241 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    : (z 241 = true) ∨ ¬ (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 298 = true) ∨ (z 297 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg0, neg5, neg4] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, neg4] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit301, neg0, neg2, neg3, neg6, neg7] using c3148
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  simpa [unit302, unit244, neg2, neg1] using c835

theorem derive57_3150 (z : ℕ → Bool)
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit240 : (z 240 = true) := by
    simpa [neg2, neg0] using c584
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg3, neg2, neg0] using c588
  have unit182 : (z 182 = true) := by
    simpa [neg4, neg2, unit240] using c536
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, neg2] using c532
  simpa [unit181, neg1, unit182] using c476

theorem derive57_3151 (z : ℕ → Bool)
    (c1172 : (z 195 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1120 : (z 80 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1116 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 79 = true))
    : ¬ (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true) ∨ (z 136 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit81 : ¬ (z 81 = true) := by
    simpa [neg1, neg2, neg0] using c1172
  have unit138 : (z 138 = true) := by
    simpa [neg2, neg0] using c1168
  have unit80 : (z 80 = true) := by
    simpa [neg3, neg2, unit138] using c1120
  have unit79 : (z 79 = true) := by
    simpa [neg4, unit80] using c1060
  simpa [unit81, unit80, neg2, unit79] using c1116

theorem derive57_3152 (z : ℕ → Bool)
    (c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c1378 : (z 142 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1530 : (z 259 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    : (z 260 = true) ∨ ¬ (z 261 = true) ∨ (z 259 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit204 : (z 204 = true) := by
    simpa [neg0, neg1, neg3] using c1636
  have unit258 : (z 258 = true) := by
    simpa [neg2, neg0] using c1533
  have unit200 : (z 200 = true) := by
    simpa [neg6, neg5, unit258] using c1436
  have unit201 : (z 201 = true) := by
    simpa [neg2, unit258, neg5] using c1487
  have unit142 : (z 142 = true) := by
    simpa [neg8, neg7, unit200] using c1378
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit143 : (z 143 = true) := by
    simpa [unit142, neg7, neg4] using c1374
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit204] using c1576
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg2, unit201, unit203] using c1530
  simpa [unit145, unit144, unit201, unit143] using c1474

theorem derive57_3153 (z : ℕ → Bool)
    (c3152 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ (z 259 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    : ¬ (z 261 = true) ∨ (z 259 = true) ∨ (z 318 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit260 : (z 260 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg7, neg8, neg9] using c3152
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg1, unit260] using c1534
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg2, unit260, neg3] using c1638
  have unit203 : (z 203 = true) := by
    simpa [neg1, unit260, neg0] using c1586
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg6, neg7, unit258] using c1435
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit260] using c1582
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, neg8] using c1426
  simpa [unit201, unit200, unit202] using c1475

theorem derive57_3154 (z : ℕ → Bool)
    (c3153 : ¬ (z 261 = true) ∨ (z 259 = true) ∨ (z 318 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    : (z 259 = true) ∨ (z 318 = true) ∨ (z 198 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg2] using c3153
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, neg3] using c1634
  simpa [unit260, neg0, unit261] using c1583

theorem derive57_3155 (z : ℕ → Bool)
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    : ¬ (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit258 : (z 258 = true) := by
    simpa [neg2, neg0] using c1484
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg1, neg2, neg0] using c1488
  have unit200 : (z 200 = true) := by
    simpa [neg3, neg2, unit258] using c1436
  simpa [unit201, unit200, neg2, neg4] using c1432

theorem derive57_3167 (z : ℕ → Bool)
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2388 : (z 333 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c3119 : (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 220 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    : ¬ (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ (z 223 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit276 : (z 276 = true) := by
    simpa [neg0, neg2] using c2384
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg1, neg0, neg2] using c2388
  have unit220 : (z 220 = true) := by
    simpa [neg3, neg2, unit276] using c2437
  have unit221 : (z 221 = true) := by
    simpa [neg4, unit220] using c3119
  simpa [unit219, unit220, neg2, unit221] using c2431

theorem derive57_3168 (z : ℕ → Bool)
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2179 : (z 158 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    : ¬ (z 270 = true) ∨ ¬ (z 215 = true) ∨ (z 216 = true) ∨ ¬ (z 326 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit214 : (z 214 = true) := by
    simpa [neg6, neg5, neg0] using c2137
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg5, neg1] using c2131
  have unit158 : (z 158 = true) := by
    simpa [neg2, neg1, unit214] using c2179
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg4, unit213, neg5] using c2088
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg0, unit214] using c2081
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, neg0] using c2034
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, neg4, neg3] using c2045
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, neg3] using c1992
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit323, neg7] using c1895
  have unit210 : (z 210 = true) := by
    simpa [unit268, unit267, unit266] using c1937
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit268, unit210, unit212] using c1980
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit212] using c1976
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit269, unit211, unit213] using c2030
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c2017
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit213] using c2073
  simpa [unit157, unit156, unit158] using c2118

theorem derive57_3169 (z : ℕ → Bool)
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c3168 : ¬ (z 270 = true) ∨ ¬ (z 215 = true) ∨ (z 216 = true) ∨ ¬ (z 326 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    : (z 216 = true) ∨ (z 328 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 217 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit326 : (z 326 = true) := by
    simpa [neg2, neg1] using c2091
  have unit215 : (z 215 = true) := by
    simpa [neg0, neg4] using c2225
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit215, neg0, unit326, neg2, neg3, neg5, neg6] using c3168
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg3] using c2084
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, unit270, neg5] using c2135
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, neg2, unit326] using c2045
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg7, unit268, unit326] using c1996
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit323, neg6] using c1895
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit324, unit266, unit268] using c1938
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit268] using c1934
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit268, unit212] using c1981
  simpa [unit211, unit269, unit268, unit267] using c1987

theorem derive57_3170 (z : ℕ → Bool)
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    : (z 270 = true) ∨ (z 328 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit326 : (z 326 = true) := by
    simpa [neg2, neg1] using c2091
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg0, neg3] using c2084
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg0, neg4] using c2135
  have unit268 : (z 268 = true) := by
    simpa [unit269, neg0] using c2033
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, neg2, unit326] using c2045
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg6, unit268, unit326] using c1996
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit323, neg5] using c1895
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit324, unit266, unit268] using c1938
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit268] using c1934
  have unit211 : (z 211 = true) := by
    simpa [unit269, unit268, unit267] using c1987
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit210, unit211, unit268] using c1981
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c2026
  simpa [unit213, unit212, unit214] using c2075

theorem derive57_3172 (z : ℕ → Bool)
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    : (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 275 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg0, neg1] using c2234
  simpa [unit274, neg0, neg2] using c2283

theorem derive57_3175 (z : ℕ → Bool)
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2630 : (z 281 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2679 : (z 168 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2673 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    : ¬ (z 223 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 281 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit224 : (z 224 = true) := by
    simpa [neg0, neg2] using c2626
  have unit167 : ¬ (z 167 = true) := by
    simpa [neg4, neg0, neg2] using c2630
  have unit168 : (z 168 = true) := by
    simpa [neg3, neg2, unit224] using c2679
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, neg2] using c2673
  simpa [unit169, unit168, neg1] using c2718

theorem derive57_3176 (z : ℕ → Bool)
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    : ¬ (z 168 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ (z 226 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit169 : (z 169 = true) := by
    simpa [neg0, neg2] using c2718
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg7, neg0, neg2] using c2722
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg6, unit169, neg5] using c2772
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c2759
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit113, unit114, neg5] using c2815
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit58, unit114] using c6
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c57
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, neg3] using c115
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c160
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c209
  simpa [unit62, unit63, neg4, neg1] using c265

theorem derive57_3177 (z : ℕ → Bool)
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit66 : (z 66 = true) := by
    simpa [neg0, neg2] using c409
  simpa [neg0, neg1, unit66] using c360

theorem derive57_3178 (z : ℕ → Bool)
    (c3170 : (z 270 = true) ∨ (z 328 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true) ∨ (z 343 = true))
    (c3169 : (z 216 = true) ∨ (z 328 = true) ∨ (z 327 = true) ∨ ¬ (z 271 = true) ∨ (z 217 = true) ∨ (z 272 = true) ∨ ¬ (z 322 = true) ∨ (z 343 = true))
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    : ¬ (z 322 = true) ∨ (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 271 = true) ∨ (z 217 = true) ∨ (z 327 = true) ∨ (z 328 = true) ∨ (z 272 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit270 : (z 270 = true) := by
    simpa [neg6, neg5, neg3, neg7, neg0, neg8] using c3170
  have unit216 : (z 216 = true) := by
    simpa [neg6, neg5, neg3, neg4, neg7, neg0, neg8] using c3169
  have unit214 : (z 214 = true) := by
    simpa [neg7, neg3, unit270] using c2137
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg4, unit216] using c2276
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit216] using c2176
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg7, unit214, unit216] using c2180
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg2, unit218, neg1] using c2377
  have unit159 : (z 159 = true) := by
    simpa [neg4, unit216, unit215] using c2229
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit216] using c2223
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c2268
  simpa [unit161, unit160, unit162] using c2317

theorem derive57_3179 (z : ℕ → Bool)
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c3154 : (z 259 = true) ∨ (z 318 = true) ∨ (z 198 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true))
    (c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1378 : (z 142 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    : (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 319 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 139 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit320 : (z 320 = true) := by
    simpa [neg0, neg1] using c1791
  have unit262 : (z 262 = true) := by
    simpa [neg3, neg2, unit320] using c1694
  have unit263 : (z 263 = true) := by
    simpa [neg0, unit320, neg2] using c1745
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg4, neg3, neg9, unit262, neg5, neg6, neg7, neg8] using c3154
  have unit261 : (z 261 = true) := by
    simpa [unit262, neg2, unit263] using c1689
  have unit140 : (z 140 = true) := by
    simpa [neg10, unit141] using c1267
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit142, neg9, neg8] using c1378
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, neg8] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, neg7, neg5] using c1436
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c1533
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, unit260, unit262] using c1638
  have unit203 : (z 203 = true) := by
    simpa [neg4, unit260, unit261] using c1586
  simpa [unit204, unit203, unit260, unit202] using c1582

theorem derive57_3180 (z : ℕ → Bool)
    (c3179 : (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 319 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 139 = true))
    (c1798 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 320 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    : (z 322 = true) ∨ ¬ (z 319 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 139 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit321 : (z 321 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9] using c3179
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg0, unit321, neg10] using c1798
  simpa [unit320, neg1, unit321] using c1742

theorem derive57_3182 (z : ℕ → Bool)
    (c3119 : (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 220 = true))
    (c2480 : (z 278 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    : ¬ (z 220 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 222 = true) ∨ (z 278 = true) ∨ (z 223 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit221 : (z 221 = true) := by
    simpa [neg4, neg0] using c3119
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg3, neg0, neg2] using c2480
  have unit165 : (z 165 = true) := by
    simpa [neg4, neg2, unit221] using c2529
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, neg2] using c2523
  simpa [unit166, unit165, neg1] using c2568

theorem derive57_3183 (z : ℕ → Bool)
    (c2572 : (z 223 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c2621 : (z 110 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c2615 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 111 = true))
    : ¬ (z 165 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 112 = true) ∨ (z 168 = true) ∨ (z 223 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg4, neg0, neg1] using c2572
  have unit166 : (z 166 = true) := by
    simpa [neg0, neg1] using c2568
  have unit111 : (z 111 = true) := by
    simpa [neg2, unit109] using c2968
  have unit110 : (z 110 = true) := by
    simpa [neg3, neg1, unit166] using c2621
  simpa [unit109, unit110, neg1, unit111] using c2615

theorem derive57_3184 (z : ℕ → Bool)
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2330 : (z 275 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 217 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ (z 220 = true) ∨ (z 275 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit218 : (z 218 = true) := by
    simpa [neg0, neg2] using c2326
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg4, neg0, neg2] using c2330
  have unit162 : (z 162 = true) := by
    simpa [neg3, neg2, unit218] using c2379
  simpa [unit161, unit162, neg2, neg1] using c2373

theorem derive57_3185 (z : ℕ → Bool)
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2287 : (z 217 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2195 : (z 272 = true) ∨ (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 328 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c3178 : ¬ (z 322 = true) ∨ (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 271 = true) ∨ (z 217 = true) ∨ (z 327 = true) ∨ (z 328 = true) ∨ (z 272 = true) ∨ (z 343 = true))
    : (z 217 = true) ∨ ¬ (z 322 = true) ∨ (z 276 = true) ∨ (z 220 = true) ∨ ¬ (z 329 = true) ∨ (z 330 = true) ∨ (z 275 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit274 : (z 274 = true) := by
    simpa [neg6, neg2] using c2333
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg0, neg6, unit274] using c2287
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit272, neg5, neg4] using c2195
  have unit327 : ¬ (z 327 = true) := by
    simpa [neg7, unit271, neg4] using c2146
  simpa [neg1, neg3, neg2, unit271, neg0, unit327, unit328, unit272, neg7] using c3178

theorem derive57_3186 (z : ℕ → Bool)
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c3184 : ¬ (z 217 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ (z 220 = true) ∨ (z 275 = true))
    (c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    : ¬ (z 217 = true) ∨ ¬ (z 219 = true) ∨ (z 165 = true) ∨ (z 220 = true) ∨ (z 275 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit218 : (z 218 = true) := by
    simpa [neg0, neg1] using c2326
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c3184
  have unit162 : (z 162 = true) := by
    simpa [neg3, neg1, unit218] using c2379
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c2418
  simpa [unit164, unit163, neg2] using c2467

theorem derive57_3187 (z : ℕ → Bool)
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c3180 : (z 322 = true) ∨ ¬ (z 319 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 139 = true) ∨ ¬ (z 345 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    : (z 139 = true) ∨ (z 314 = true) ∨ (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg5, neg7] using c1384
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg5] using c1333
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg4, neg3] using c1326
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit197, unit255, unit254] using c1287
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c1234
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg12, unit251, neg9] using c1146
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg4] using c1275
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, unit197, unit196] using c1229
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg8, neg2, neg6, neg7, neg1, neg5, neg3, neg4, neg0, neg11] using c3180
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c1176
  have unit317 : (z 317 = true) := by
    simpa [neg2, unit319] using c1641
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit194, unit252, unit251] using c1137
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg10, neg9] using c1094
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg12, unit254, unit310] using c1296
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg12, neg7, unit313] using c1446
  have unit316 : (z 316 = true) := by
    simpa [unit315, neg1] using c1491
  simpa [neg6, unit315, unit316, unit317] using c1544

theorem derive57_3188 (z : ℕ → Bool)
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    : (z 315 = true) ∨ ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit316 : (z 316 = true) := by
    simpa [neg0, neg2] using c1491
  simpa [neg3, neg0, unit316, neg1] using c1544

theorem derive57_3189 (z : ℕ → Bool)
    (c3188 : (z 315 = true) ∨ ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1497 : (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 316 = true))
    : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit315 : (z 315 = true) := by
    simpa [neg0, neg1, neg2] using c3188
  have unit316 : (z 316 = true) := by
    simpa [unit315, neg0] using c1542
  simpa [neg1, unit315, neg3, unit316] using c1497

theorem derive57_3190 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3187 : (z 139 = true) ∨ (z 314 = true) ∨ (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c2997 : (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 345 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    : (z 314 = true) ∨ (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit307 : (z 307 = true) := by
    simpa [neg10, neg9] using c1041
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg4, neg6] using c1384
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg4] using c1333
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg3, neg2] using c1326
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit197, unit255, unit254] using c1287
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c1234
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg13, unit251, unit307] using c1146
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg13, neg12] using c98
  have unit139 : (z 139 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, unit307, neg10, neg12, neg13] using c3187
  have unit195 : (z 195 = true) := by
    simpa [unit253, unit197, unit139] using c1227
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg0, neg5, neg12] using c3189
  have unit316 : (z 316 = true) := by
    simpa [unit317, neg1] using c1591
  have unit313 : (z 313 = true) := by
    simpa [neg0, unit316, neg12] using c2997
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg4, neg0, unit313] using c1395
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit312, unit313] using c1342
  have unit310 : (z 310 = true) := by
    simpa [unit311, unit312] using c1291
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit309, unit310] using c1192
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit343, neg10, unit308] using c1093
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit308, unit250, unit252] using c1135
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c1084
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c1126
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg9, neg11, unit249] using c985
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1075
  simpa [unit191, neg8, unit192] using c976

theorem derive57_3191 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3190 : (z 314 = true) ∨ (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    : (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit307 : (z 307 = true) := by
    simpa [neg9, neg8] using c1041
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg3, neg5] using c1384
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg3] using c1333
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg2, neg1] using c1326
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit197, unit255, unit254] using c1287
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c1234
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg12, unit251, unit307] using c1146
  have unit314 : (z 314 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3190
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg3, neg5, unit314] using c1439
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c1533
  have unit316 : (z 316 = true) := by
    simpa [neg12, neg0, unit260] using c1593
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit316] using c1492
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg12, neg5, unit315] using c1446
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit313, unit314] using c1392
  have unit311 : (z 311 = true) := by
    simpa [unit312, unit313] using c1341
  have unit310 : (z 310 = true) := by
    simpa [neg12, unit312, unit254] using c1293
  simpa [unit253, unit309, unit310, unit311] using c1244

theorem derive57_3192 (z : ℕ → Bool)
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true))
    : ¬ (z 308 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit250 : (z 250 = true) := by
    simpa [neg4, neg3, neg0] using c1094
  simpa [neg2, neg1, neg0, unit250] using c1140

theorem derive57_3193 (z : ℕ → Bool)
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3191 : (z 318 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c3192 : ¬ (z 308 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    : ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg2, neg4] using c1384
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg2] using c1333
  have unit307 : (z 307 = true) := by
    simpa [neg8, neg7] using c1041
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg1, neg0] using c1326
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit197, unit255, unit254] using c1287
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c1234
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg11, unit251, unit307] using c1146
  have unit318 : (z 318 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c3191
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit251, unit252, unit307, neg8] using c3192
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg11, unit254, unit310] using c1296
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg11, neg4, unit313] using c1446
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg2, unit312, unit313] using c1394
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg3, unit315, unit316] using c1544
  simpa [unit317, unit316, unit318] using c1592

theorem derive57_3194 (z : ℕ → Bool)
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3192 : ¬ (z 308 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    : (z 253 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, neg2] using c1234
  have unit251 : (z 251 = true) := by
    simpa [unit252, neg0] using c1183
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit251, unit252, neg3, neg4] using c3192
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg5, neg4, unit308] using c1093
  simpa [unit308, unit250, unit252, neg1] using c1135

theorem derive57_3195 (z : ℕ → Bool)
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3193 : ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c3194 : (z 253 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    : (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg1, neg3] using c1384
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg1] using c1333
  have unit307 : (z 307 = true) := by
    simpa [neg7, neg6] using c1041
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg10, neg9] using c98
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10] using c3193
  have unit197 : (z 197 = true) := by
    simpa [neg0, unit199] using c1325
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, unit197, unit254] using c1282
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c1226
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c1175
  have unit253 : (z 253 = true) := by
    simpa [unit194, unit254, unit307, neg7, unit343] using c3194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit255, unit254, unit253] using c1290
  have unit252 : (z 252 = true) := by
    simpa [unit196, unit253, unit254] using c1236
  have unit309 : (z 309 = true) := by
    simpa [unit343, unit311, unit253] using c1243
  have unit251 : (z 251 = true) := by
    simpa [unit195, unit252, unit253] using c1186
  simpa [neg10, unit251, unit307, unit309] using c1146

theorem derive57_3196 (z : ℕ → Bool)
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    : (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 343 = true) ∨ (z 195 = true) ∨ ¬ (z 252 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ (z 306 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg0, neg1, neg7] using c1340
  have unit198 : (z 198 = true) := by
    simpa [neg0, neg1, neg7] using c1337
  have unit310 : (z 310 = true) := by
    simpa [neg9, unit312, neg7] using c1293
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg5, unit310] using c1192
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg2, neg8, unit308] using c1093
  have unit194 : (z 194 = true) := by
    simpa [unit250, neg6, neg4] using c1136
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg3, unit194] using c1176
  have unit197 : (z 197 = true) := by
    simpa [unit196, neg3] using c1225
  simpa [unit196, unit197, neg7, unit198] using c1281

theorem derive57_3197 (z : ℕ → Bool)
    (c3098 : (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c939 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true))
    : ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 343 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg2, neg0, neg1, neg5] using c3098
  simpa [unit246, neg0, neg3, neg4] using c939

theorem derive57_3198 (z : ℕ → Bool)
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c3197 : ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 343 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2922 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c3095 : ¬ (z 244 = true) ∨ (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1693 : (z 343 = true) ∨ (z 318 = true) ∨ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c235 : (z 290 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 176 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c193 : (z 343 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 232 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c186 : (z 175 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c1948 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 323 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c32 : (z 172 = true) ∨ (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1990 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2789 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 285 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2739 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 284 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2290 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    : ¬ (z 194 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 345 = true) ∨ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg11, neg4] using c98
  have unit307 : (z 307 = true) := by
    simpa [neg9, neg8] using c1041
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg11, neg6, unit307] using c1146
  have unit304 : (z 304 = true) := by
    simpa [neg11, neg9, neg10] using c993
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg5, neg0] using c1176
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg5, neg0, neg6] using c1132
  have unit197 : (z 197 = true) := by
    simpa [unit196, neg5] using c1225
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, neg0] using c1076
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1025
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, neg7] using c1281
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit192, unit191, neg10] using c982
  have unit257 : (z 257 = true) := by
    simpa [unit199, neg1, neg2] using c1387
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c926
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c875
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c1525
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit189, unit343, unit304, neg10, neg11] using c3197
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg10] using c934
  have unit245 : (z 245 = true) := by
    simpa [unit247, neg10] using c2922
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit247, neg8, unit304] using c945
  have unit249 : (z 249 = true) := by
    simpa [neg8, unit247, unit191] using c985
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit245] using c832
  have unit301 : (z 301 = true) := by
    simpa [neg11, unit303, unit245] using c843
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit250 : (z 250 = true) := by
    simpa [unit249, neg6] using c1084
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c776
  have unit244 : (z 244 = true) := by
    simpa [unit302, unit246, unit188] using c835
  have unit308 : (z 308 = true) := by
    simpa [unit343, neg9, unit250] using c1093
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c725
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit301, unit245] using c789
  have unit241 : (z 241 = true) := by
    simpa [unit244, unit302, unit301, neg4, unit343, unit245] using c3095
  have unit242 : (z 242 = true) := by
    simpa [unit186, unit243, unit244] using c736
  have unit300 : (z 300 = true) := by
    simpa [unit343, unit302, unit244] using c793
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit242] using c682
  have unit299 : (z 299 = true) := by
    simpa [unit185, unit241, unit243] using c688
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg11, unit242, unit300] using c696
  have unit312 : (z 312 = true) := by
    simpa [neg11, unit310, neg7] using c1293
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c626
  have unit240 : (z 240 = true) := by
    simpa [unit184, unit241, unit242] using c636
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit343, unit241, unit299] using c646
  have unit313 : (z 313 = true) := by
    simpa [unit312, neg4, neg3] using c1348
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit343, neg1, unit312] using c1396
  have unit239 : (z 239 = true) := by
    simpa [unit183, unit240, unit241] using c586
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c591
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg11, unit257, unit313] using c1446
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit314, unit200, neg1] using c1438
  have unit295 : (z 295 = true) := by
    simpa [neg11, unit297, unit239] using c543
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit239] using c532
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit296, unit240] using c539
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c476
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit343, unit238, unit296] using c496
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, unit239] using c486
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg11, unit260, unit316] using c1596
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, neg4] using c3189
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit260] using c1581
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c425
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c442
  have unit236 : (z 236 = true) := by
    simpa [unit180, unit237, unit238] using c436
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit317] using c1641
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit203] using c1626
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit236] using c382
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit293, unit179, unit237] using c388
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c391
  have unit262 : (z 262 = true) := by
    simpa [unit204, unit261, unit260] using c1637
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit204] using c1675
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c334
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit235, unit293, unit292] using c345
  have unit320 : (z 320 = true) := by
    simpa [unit343, unit318, unit262] using c1693
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c283
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg11, unit263, unit319] using c1746
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit320, unit262] using c1740
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit205, unit206, unit263] using c1731
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit233] using c232
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit234, unit176] using c235
  have unit289 : (z 289 = true) := by
    simpa [neg11, unit291, unit233] using c243
  have unit288 : (z 288 = true) := by
    simpa [unit343, unit290, unit232] using c193
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit321, unit320] using c1792
  have unit323 : (z 323 = true) := by
    simpa [unit322, unit321] using c1841
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, unit206] using c1776
  have unit265 : (z 265 = true) := by
    simpa [unit207, unit264, unit263] using c1787
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c176
  have unit231 : (z 231 = true) := by
    simpa [unit175, unit232, unit233] using c186
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit287 : (z 287 = true) := by
    simpa [unit288, neg4, unit289] using c147
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c1825
  have unit266 : (z 266 = true) := by
    simpa [unit208, unit265, unit264] using c1837
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit324 : (z 324 = true) := by
    simpa [neg11, unit322, unit266] using c1893
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit266] using c1881
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit323, unit265] using c1890
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit325 : (z 325 = true) := by
    simpa [unit324, neg4, unit323] using c1948
  have unit268 : (z 268 = true) := by
    simpa [unit210, unit267, unit266] using c1937
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit285 : (z 285 = true) := by
    simpa [unit172, unit229, unit230] using c32
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit343, unit268, unit324] using c1996
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit325, unit267] using c1990
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit284 : (z 284 = true) := by
    simpa [unit228, unit285, unit229] using c2836
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit326, unit325] using c2042
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit326, unit212, unit268] using c2038
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit269] using c2031
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit341, unit285] using c2789
  have unit340 : (z 340 = true) := by
    simpa [neg11, unit342, unit284] using c2793
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit328 : (z 328 = true) := by
    simpa [unit327, unit326] using c2091
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c2084
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c2076
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit343, unit283, unit341] using c2746
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit340, unit284] using c2739
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c2133
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit271, unit327, unit328] using c2144
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c2125
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit281 : (z 281 = true) := by
    simpa [unit225, unit282, unit283] using c2686
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg11, unit272, unit328] using c2196
  have unit273 : (z 273 = true) := by
    simpa [unit329, unit271, unit215] using c2185
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit272] using c2181
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit338, unit224, unit282] using c2638
  have unit331 : (z 331 = true) := by
    simpa [unit330, unit329] using c2241
  have unit274 : (z 274 = true) := by
    simpa [unit216, unit273, unit272] using c2237
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit331, unit273] using c2290
  have unit332 : (z 332 = true) := by
    simpa [unit343, unit330, unit274] using c2293
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg11, unit275, unit331] using c2346
  have unit334 : (z 334 = true) := by
    simpa [neg11, unit336, unit278] using c2493
  simpa [unit333, unit332, unit334] using c2392

theorem derive57_3199 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c3196 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 343 = true) ∨ (z 195 = true) ∨ ¬ (z 252 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ (z 306 = true) ∨ (z 344 = true))
    (c3198 : ¬ (z 194 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 345 = true) ∨ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    : ¬ (z 345 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit307 : (z 307 = true) := by
    simpa [neg5, neg4] using c1041
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg7, neg1, unit307] using c1146
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, neg1, neg3] using c1188
  have unit252 : (z 252 = true) := by
    simpa [neg1, neg3] using c1184
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg7, neg0] using c98
  have unit311 : (z 311 = true) := by
    simpa [unit343, unit309, neg3] using c1243
  have unit255 : (z 255 = true) := by
    simpa [neg2, unit311, neg3] using c1290
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit343, unit195, unit252, unit309, neg1, neg2, neg5, neg7] using c3196
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit256, unit255, unit311, neg0, unit195, neg1, neg2, neg4, neg5, neg6, neg7] using c3198
  have unit250 : (z 250 = true) := by
    simpa [unit194, neg1, unit252] using c1136
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit308 : (z 308 = true) := by
    simpa [unit343, neg5, unit250] using c1093
  have unit310 : (z 310 = true) := by
    simpa [unit196, unit252, neg2] using c1238
  simpa [unit309, unit308, unit310] using c1192

theorem derive57_3200 (z : ℕ → Bool)
    (c948 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 303 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c3103 : ¬ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 343 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    : ¬ (z 343 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg1, neg2, neg0] using c948
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, neg2] using c892
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, neg0] using c3103
  simpa [unit302, unit301, unit303] using c841

theorem derive57_3201 (z : ℕ → Bool)
    (c2922 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1037 : (z 192 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c639 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 242 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c597 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 298 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c424 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 122 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c395 : (z 236 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3020 : (z 237 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 123 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 236 = true) ∨ ¬ (z 234 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c277 : (z 234 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 120 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c228 : (z 119 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    : ¬ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 301 = true) ∨ (z 247 = true) ∨ (z 302 = true) ∨ (z 343 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit245 : (z 245 = true) := by
    simpa [neg4, neg7] using c2922
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg4, neg7] using c934
  have unit345 : (z 345 = true) := by
    simpa [neg6, neg8] using c45
  have unit195 : (z 195 = true) := by
    simpa [neg1, neg0, neg2] using c1186
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg1, neg0] using c1134
  have unit249 : (z 249 = true) := by
    simpa [unit250, neg1] using c1083
  have unit192 : (z 192 = true) := by
    simpa [unit250, unit249, neg7] using c1037
  have unit191 : (z 191 = true) := by
    simpa [neg4, neg7, unit249] using c986
  have unit190 : (z 190 = true) := by
    simpa [unit191, neg7, unit192] using c981
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit195] using c1126
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg1, unit193, unit195] using c1130
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit250, unit192, unit194] using c1080
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1067
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit192] using c1024
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c968
  have unit189 : (z 189 = true) := by
    simpa [unit133, unit190, unit191] using c928
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c917
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit246, unit132, unit190] using c880
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit133, unit132, unit189] using c874
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit188, unit246, unit245] using c837
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c826
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit131, unit132] using c818
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c784
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c733
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit244, neg5, neg3] using c795
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c775
  have unit129 : (z 129 = true) := by
    simpa [unit130, unit131] using c767
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg3] using c742
  have unit298 : (z 298 = true) := by
    simpa [neg8, unit300, unit242] using c693
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit130, unit129, unit186] using c724
  have unit185 : (z 185 = true) := by
    simpa [unit243, unit187, unit129] using c727
  have unit184 : (z 184 = true) := by
    simpa [unit128, unit185, unit186] using c678
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit128, unit129] using c668
  have unit241 : (z 241 = true) := by
    simpa [unit299, unit243, unit185] using c685
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit241, unit185] using c631
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit128] using c617
  have unit297 : (z 297 = true) := by
    simpa [neg6, unit299, unit241] using c643
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit298, unit242] using c639
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit127, unit126, unit183] using c574
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit345, unit298] using c597
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit297, unit241] using c589
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit240, unit184] using c581
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit125, unit126] using c518
  have unit181 : (z 181 = true) := by
    simpa [unit125, unit182, unit183] using c528
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit296, unit240] using c539
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg8, unit239, unit297] using c546
  have unit180 : (z 180 = true) := by
    simpa [unit124, unit181, unit182] using c478
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit125] using c467
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, unit181, unit239] using c488
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg6, unit238, unit296] using c496
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit294, unit180, unit238] using c438
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit124, unit123, unit180] using c424
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit237, unit123, unit181] using c430
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit236, unit294, unit293] using c395
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit237, unit239, unit123, unit124, unit183, unit236] using c3020
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, unit123] using c368
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c317
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c376
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c342
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c284
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit178, unit120] using c277
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233, unit291, unit290] using c245
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c233
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit121, unit120, unit177] using c274
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit175 : (z 175 = true) := by
    simpa [unit119, unit176, unit177] using c228
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c141
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  simpa [unit288, unit174, unit230, unit232] using c138

theorem derive57_3202 (z : ℕ → Bool)
    (c3201 : ¬ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 301 = true) ∨ (z 247 = true) ∨ (z 302 = true) ∨ (z 343 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true))
    : (z 251 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 301 = true) ∨ (z 247 = true) ∨ (z 302 = true) ∨ (z 343 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg7, neg8] using c3201
  have unit250 : (z 250 = true) := by
    simpa [neg0, unit252] using c1133
  have unit249 : (z 249 = true) := by
    simpa [neg7, unit250] using c1034
  simpa [neg0, unit250, neg6, unit249] using c1090

theorem derive57_3203 (z : ℕ → Bool)
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c3200 : ¬ (z 343 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3202 : (z 251 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 301 = true) ∨ (z 247 = true) ∨ (z 302 = true) ∨ (z 343 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3199 : ¬ (z 345 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    : ¬ (z 253 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit304 : (z 304 = true) := by
    simpa [neg5, neg3, neg4] using c993
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg1, unit304] using c892
  have unit301 : (z 301 = true) := by
    simpa [unit302, neg1] using c841
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg2, unit304] using c3200
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit343, neg1, neg2] using c943
  have unit345 : (z 345 = true) := by
    simpa [unit343, neg5] using c45
  have unit307 : (z 307 = true) := by
    simpa [neg3, neg2] using c1041
  have unit251 : (z 251 = true) := by
    simpa [neg0, unit301, unit247, unit302, unit343, unit307, neg4, neg5] using c3202
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit251, unit307] using c1146
  have unit252 : (z 252 = true) := by
    simpa [unit251, neg0] using c1184
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit345, unit251, neg0, neg2, neg3, neg4, neg5] using c3199
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, neg0] using c1188
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit254, neg0, unit252] using c1240
  have unit196 : (z 196 = true) := by
    simpa [unit254, neg0, unit252] using c1237
  have unit308 : (z 308 = true) := by
    simpa [unit309, unit310] using c1191
  have unit193 : (z 193 = true) := by
    simpa [unit195, unit196] using c3048
  have unit250 : (z 250 = true) := by
    simpa [neg3, unit307, unit308] using c1094
  have unit249 : (z 249 = true) := by
    simpa [neg4, unit250] using c1034
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg3, neg4, unit250] using c1038
  have unit191 : (z 191 = true) := by
    simpa [unit247, neg4, unit249] using c986
  simpa [unit192, unit191, unit193] using c1026

theorem derive57_3205 (z : ℕ → Bool)
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 230 = true) ∨ (z 288 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg4, neg3, neg0] using c138
  simpa [unit174, neg1, neg0, neg2] using c181

theorem derive57_3208 (z : ℕ → Bool)
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    : ¬ (z 177 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 293 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg6, neg0, neg2] using c281
  have unit235 : (z 235 = true) := by
    simpa [neg4, neg5, neg0] using c285
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, neg0] using c326
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, neg2] using c337
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit179, unit180, neg1] using c431
  simpa [unit237, unit236, neg3, unit235] using c390

theorem derive57_3209 (z : ℕ → Bool)
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3208 : ¬ (z 177 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 293 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c2913 : ¬ (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c324 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 120 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2882 : ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2897 : (z 273 = true) ∨ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    : ¬ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit286 : (z 286 = true) := by
    simpa [neg5] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg5, neg6, unit287] using c148
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit288, unit287, unit286] using c96
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit288, unit344, neg6] using c152
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [neg2, neg3] using c183
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, neg5, unit342, unit343, unit344, neg6] using c2864
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit343, unit339, unit341] using c2743
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit174 : (z 174 = true) := by
    simpa [neg2, unit231, unit230] using c137
  have unit234 : (z 234 = true) := by
    simpa [neg3, neg2] using c233
  have unit290 : (z 290 = true) := by
    simpa [neg5, unit288] using c191
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg3, neg5, unit290] using c244
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg0, unit234, unit293, unit291, neg3, neg4] using c3208
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg3, unit234] using c286
  have unit178 : (z 178 = true) := by
    simpa [unit177, neg4] using c275
  have unit175 : (z 175 = true) := by
    simpa [neg4, unit177] using c225
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit118 : (z 118 = true) := by
    simpa [neg4, unit175, unit174] using c179
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit229, unit173] using c27
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, neg0, unit237] using c488
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit300 : (z 300 = true) := by
    simpa [unit299, neg1] using c742
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit299, unit300] using c694
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit242, unit298, unit239, neg0] using c2913
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c533
  have unit180 : (z 180 = true) := by
    simpa [unit236, unit237, unit238] using c436
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c376
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit236, unit178, unit180] using c380
  have unit121 : (z 121 = true) := by
    simpa [unit177, unit178, unit179] using c328
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit122, unit121, unit178] using c324
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c268
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit175] using c174
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c118
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit116, unit115, unit172] using c20
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit115] using c2818
  have unit226 : (z 226 = true) := by
    simpa [unit170, unit227, unit228] using c2778
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit283, unit169, unit227] using c2730
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit222 : (z 222 = true) := by
    simpa [unit280, unit224, unit166] using c2577
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit279, unit223] using c2531
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit278, unit222] using c2481
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit330, unit333, unit336, unit288, neg5, unit342, unit343, unit344, neg6] using c2882
  have unit271 : (z 271 = true) := by
    simpa [unit273, unit274, unit329, unit277, unit332, unit280, unit336, unit283, unit338, unit339, unit285, unit229, unit342] using c2897
  simpa [unit343, unit327, unit329, unit271] using c2143

theorem derive57_3210 (z : ℕ → Bool)
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c3011 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 181 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    : ¬ (z 179 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 118 = true) ∨ (z 236 = true) ∨ (z 177 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit293 : (z 293 = true) := by
    simpa [neg7, neg8] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg3, neg7, unit293] using c394
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit178 : (z 178 = true) := by
    simpa [neg4, neg10] using c275
  have unit121 : (z 121 = true) := by
    simpa [neg4, unit178, neg0] using c328
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg5, neg1, neg0] using c432
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, neg3, neg1] using c436
  have unit182 : (z 182 = true) := by
    simpa [neg5, unit180] using c475
  have unit122 : (z 122 = true) := by
    simpa [unit180, neg0, unit178] using c379
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, neg3] using c3018
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit178, unit122] using c323
  have unit123 : (z 123 = true) := by
    simpa [neg3, neg1, unit238, neg5, unit122, neg7, neg8, neg9] using c3011
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit119 : (z 119 = true) := by
    simpa [neg2, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg10, neg2, unit120] using c222
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg4, unit119, unit121] using c272
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c259
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit121] using c315
  have unit300 : (z 300 = true) := by
    simpa [unit299, neg6] using c742
  have unit67 : (z 67 = true) := by
    simpa [unit65, unit64] using c3177
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit299, unit300] using c694
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg5, unit67, unit123] using c472
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit242] using c634
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit125, neg5, unit182] using c528
  simpa [unit183, unit239, unit240, unit241] using c586

theorem derive57_3211 (z : ℕ → Bool)
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3210 : ¬ (z 179 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 118 = true) ∨ (z 236 = true) ∨ (z 177 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    : (z 177 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 234 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg7, neg4] using c286
  have unit178 : (z 178 = true) := by
    simpa [neg0, neg8] using c275
  have unit175 : (z 175 = true) := by
    simpa [neg8, neg0] using c225
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, neg4] using c334
  have unit118 : (z 118 = true) := by
    simpa [neg8, unit175, neg3] using c179
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit237, unit118, unit236, neg0, neg1, neg2, neg5, neg6, neg7, neg8] using c3210
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg1] using c425
  simpa [unit179, unit178, unit180] using c376

theorem derive57_3212 (z : ℕ → Bool)
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c3209 : ¬ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true))
    (c3211 : (z 177 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 234 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c3066 : ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 345 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c3074 : ¬ (z 238 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 240 = true) ∨ (z 296 = true) ∨ (z 241 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c3083 : (z 344 = true) ∨ (z 304 = true) ∨ (z 248 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    : ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit286 : (z 286 = true) := by
    simpa [neg4] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg4, neg5, unit287] using c148
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [neg1, neg2] using c183
  have unit174 : (z 174 = true) := by
    simpa [neg1, unit231, unit230] using c137
  have unit234 : (z 234 = true) := by
    simpa [neg2, neg1] using c233
  have unit290 : (z 290 = true) := by
    simpa [neg4, unit288] using c191
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg2, neg4, unit290] using c244
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit288, unit287, unit286] using c96
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit288, unit344, neg5] using c152
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3209
  have unit177 : (z 177 = true) := by
    simpa [unit181, neg0, unit174, unit234, unit292, unit291, neg2, neg3] using c3211
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg3, unit177, unit234] using c281
  have unit235 : (z 235 = true) := by
    simpa [unit291, neg2, unit177] using c285
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, unit234] using c337
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c425
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit295 : (z 295 = true) := by
    simpa [unit294, neg5] using c3066
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit294, unit236] using c440
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit295, unit237] using c490
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, unit238] using c537
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit297, unit183, unit239] using c588
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, unit240] using c581
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit238, unit240, unit296, unit241] using c3074
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit302 : (z 302 = true) := by
    simpa [unit343, unit300, unit244] using c793
  have unit245 : (z 245 = true) := by
    simpa [unit244, neg0, unit243] using c790
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, neg0] using c846
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit307 : (z 307 = true) := by
    simpa [unit344, unit304, unit248, unit343, unit245] using c3083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  simpa [unit306, unit305, unit307] using c1042

theorem derive57_3213 (z : ℕ → Bool)
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c3212 : ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true))
    (c302 : (z 291 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c3066 : ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 345 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3090 : ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ (z 296 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    : ¬ (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ (z 291 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit290 : (z 290 = true) := by
    simpa [neg10, neg5] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, neg5] using c3084
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg7, neg8, neg9, neg10, neg0] using c3212
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg5, unit344, neg0] using c302
  have unit295 : (z 295 = true) := by
    simpa [neg4, neg0] using c3066
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, neg0] using c3068
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, neg3, neg4] using c496
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, neg2, unit295] using c546
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c741
  have unit241 : (z 241 = true) := by
    simpa [neg1, neg2, unit296, unit299, unit300] using c3090
  simpa [unit297, neg6, neg2, unit241] using c588

theorem derive57_3214 (z : ℕ → Bool)
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c3213 : ¬ (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ (z 291 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true))
    (c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c3102 : ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 343 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c2543 : (z 345 = true) ∨ (z 335 = true) ∨ (z 337 = true) ∨ ¬ (z 279 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c2297 : (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 332 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c1248 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 309 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1631 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 205 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1687 : (z 205 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    : (z 291 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 177 = true) ∨ (z 181 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit234 : (z 234 = true) := by
    simpa [neg5, neg4] using c233
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg6, neg2, unit234] using c281
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, neg2] using c326
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg3] using c425
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg3, unit180] using c476
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg3] using c525
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg6, neg2] using c226
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg6] using c175
  have unit231 : (z 231 = true) := by
    simpa [neg4, neg5] using c183
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit175, unit174, unit231] using c132
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit173, unit174] using c74
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit286 : (z 286 = true) := by
    simpa [neg7] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit290 : (z 290 = true) := by
    simpa [neg7, neg0] using c241
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg5, neg2] using c285
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, neg0] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg7, unit290] using c192
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg0, unit290] using c292
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, unit234] using c337
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit293 : (z 293 = true) := by
    simpa [unit292, neg0] using c341
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit238 : (z 238 = true) := by
    simpa [neg1, unit294, unit236] using c440
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit239 : (z 239 = true) := by
    simpa [neg3, unit238, neg1] using c487
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, unit238] using c537
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, unit240] using c581
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit240, unit239, unit238, unit294, neg0, unit183, neg4, neg5, neg6, neg7] using c3213
  have unit343 : (z 343 = true) := by
    simpa [unit344, unit345] using c97
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, neg1, unit293] using c446
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit343, unit287] using c43
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit297 : (z 297 = true) := by
    simpa [unit344, unit295, unit239] using c543
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit342, unit229] using c2839
  have unit298 : (z 298 = true) := by
    simpa [unit345, unit296, unit240] using c593
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit297, unit239] using c590
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit283 : (z 283 = true) := by
    simpa [unit227, unit284, unit285] using c2786
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit343] using c3102
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit282 : (z 282 = true) := by
    simpa [unit226, unit283, unit284] using c2736
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit344, unit242, unit298] using c696
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit300, unit186, unit242] using c738
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit338 : (z 338 = true) := by
    simpa [unit345, unit340, unit282] using c2693
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit339, unit283] using c2689
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit280 : (z 280 = true) := by
    simpa [unit224, unit281, unit282] using c2636
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit279 : (z 279 = true) := by
    simpa [unit223, unit280, unit281] using c2586
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit335 : (z 335 = true) := by
    simpa [unit345, unit337, unit279] using c2543
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit336, unit222, unit280] using c2538
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit248 : (z 248 = true) := by
    simpa [unit190, unit247, unit246] using c937
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, unit336, unit335] using c2495
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit345, unit249, unit305] using c1046
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit332 : (z 332 = true) := by
    simpa [unit345, unit334, unit276] using c2393
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit275 : (z 275 = true) := by
    simpa [unit333, unit277, unit219] using c2385
  have unit251 : (z 251 = true) := by
    simpa [unit193, unit250, unit249] using c1087
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit252 : (z 252 = true) := by
    simpa [unit194, unit251, unit250] using c1137
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit343, unit332] using c2297
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit343, unit309] using c1248
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit273] using c2232
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit344, unit254, unit310] using c1296
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit215, unit272, unit273] using c2186
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit345, unit255, unit311] using c1346
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit312, unit198, unit254] using c1338
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit270 : (z 270 = true) := by
    simpa [unit214, unit271, unit272] using c2136
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit326 : (z 326 = true) := by
    simpa [unit345, unit328, unit270] using c2093
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit270] using c2082
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit326, unit270] using c2039
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit345, unit258, unit314] using c1496
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit258] using c1481
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : (z 260 = true) := by
    simpa [unit202, unit259, unit258] using c1537
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c1526
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c1575
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit318 : (z 318 = true) := by
    simpa [unit344, unit316, unit260] using c1593
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit324, unit210, unit268] using c1938
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit203, unit204, unit261] using c1631
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit345, unit261, unit317] using c1646
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit263 : (z 263 = true) := by
    simpa [unit205, unit262, unit261] using c1687
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, unit323] using c1842
  simpa [unit344, unit319, unit321, unit263] using c1743

theorem derive57_3215 (z : ℕ → Bool)
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3214 : (z 291 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 177 = true) ∨ (z 181 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c29 : (z 229 = true) ∨ (z 285 = true) ∨ (z 230 = true))
    (c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c395 : (z 236 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2840 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 284 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2690 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2644 : (z 281 = true) ∨ (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 339 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2594 : (z 280 = true) ∨ (z 336 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 338 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2540 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 278 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c889 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 247 = true))
    (c2390 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2344 : (z 275 = true) ∨ (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 333 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2294 : (z 274 = true) ∨ (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 332 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2240 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 272 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2090 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 269 = true))
    (c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c2044 : (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1994 : (z 268 = true) ∨ (z 324 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 326 = true))
    (c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    : ¬ (z 237 = true) ∨ ¬ (z 177 = true) ∨ (z 181 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit231 : (z 231 = true) := by
    simpa [neg3, neg4] using c183
  have unit234 : (z 234 = true) := by
    simpa [neg4, neg3] using c233
  have unit286 : (z 286 = true) := by
    simpa [neg6] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit291 : (z 291 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c3214
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg4, neg6, unit291] using c244
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg4, unit234, unit291] using c289
  have unit288 : (z 288 = true) := by
    simpa [neg6, unit290] using c191
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit345 : ¬ (z 345 = true) := by
    simpa [neg6, unit288, unit287] using c148
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg3, unit231, unit288] using c140
  have unit292 : (z 292 = true) := by
    simpa [unit345, unit290, unit234] using c293
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c82
  have unit293 : (z 293 = true) := by
    simpa [unit235, unit292, unit291] using c345
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit230] using c29
  have unit342 : (z 342 = true) := by
    simpa [unit229, unit286, unit287] using c40
  have unit294 : (z 294 = true) := by
    simpa [unit236, unit293, unit292] using c395
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, neg0, unit293] using c446
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit229, unit285, unit342] using c2840
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit236, neg0, unit294] using c439
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit236] using c3018
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit298 : (z 298 = true) := by
    simpa [unit345, unit296, unit240] using c593
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit283, unit282, unit339] using c2690
  have unit338 : (z 338 = true) := by
    simpa [unit345, unit340, unit282] using c2693
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit239, unit240, unit297] using c589
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit337 : (z 337 = true) := by
    simpa [unit281, unit338, unit339] using c2644
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit299 : (z 299 = true) := by
    simpa [unit241, unit298, unit297] using c645
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : (z 336 = true) := by
    simpa [unit280, unit337, unit338] using c2594
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit300 : (z 300 = true) := by
    simpa [unit242, unit299, unit298] using c695
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit280, unit279, unit336] using c2540
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit243, unit300] using c739
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit332 : (z 332 = true) := by
    simpa [unit345, unit334, unit276] using c2393
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit245, unit246, unit303] using c889
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit277, unit276, unit333] using c2390
  have unit331 : (z 331 = true) := by
    simpa [unit275, unit332, unit333] using c2344
  have unit304 : (z 304 = true) := by
    simpa [unit345, unit302, unit246] using c893
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit305 : (z 305 = true) := by
    simpa [unit247, unit304, unit303] using c945
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit330 : (z 330 = true) := by
    simpa [unit274, unit331, unit332] using c2294
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit345, unit249, unit305] using c1046
  have unit306 : (z 306 = true) := by
    simpa [unit248, unit305, unit304] using c995
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit274, unit273, unit330] using c2240
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit248, unit249, unit306] using c1039
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit251, unit252, unit309] using c1189
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : (z 326 = true) := by
    simpa [unit345, unit328, unit270] using c2093
  have unit311 : (z 311 = true) := by
    simpa [unit253, unit310, unit309] using c1245
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit271, unit270, unit327] using c2090
  have unit312 : (z 312 = true) := by
    simpa [unit254, unit311, unit310] using c1295
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit345, unit255, unit311] using c1346
  have unit325 : (z 325 = true) := by
    simpa [unit269, unit326, unit327] using c2044
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit254, unit255, unit312] using c1339
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit324 : (z 324 = true) := by
    simpa [unit268, unit325, unit326] using c1994
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit268, unit267, unit324] using c1940
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit345, unit267, unit325] using c1946
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit257, unit258, unit315] using c1489
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c1833
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit265, unit264, unit321] using c1790
  have unit320 : (z 320 = true) := by
    simpa [unit345, unit322, unit264] using c1793
  have unit317 : (z 317 = true) := by
    simpa [unit259, unit316, unit315] using c1545
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c1583
  have unit319 : (z 319 = true) := by
    simpa [unit263, unit320, unit321] using c1744
  simpa [unit345, unit261, unit317, unit319] using c1646

theorem derive57_3216 (z : ℕ → Bool)
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, neg2] using c334
  simpa [unit236, neg0, neg1] using c383

theorem derive57_3217 (z : ℕ → Bool)
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    : (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg1] using c3216
  have unit177 : (z 177 = true) := by
    simpa [neg2, neg1, unit235] using c286
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg3, unit177, neg1] using c281
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, neg1] using c337
  simpa [unit179, neg0, unit236, unit235] using c387

theorem derive57_3218 (z : ℕ → Bool)
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit180 : (z 180 = true) := by
    simpa [neg0, neg2] using c425
  simpa [neg0, neg1, unit180] using c376

theorem derive57_3219 (z : ℕ → Bool)
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1944 : (z 267 = true) ∨ (z 323 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 325 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1969 : (z 211 = true) ∨ (z 153 = true) ∨ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2027 : (z 269 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 155 = true))
    (c1965 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 98 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2470 : (z 107 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2074 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 155 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2422 : (z 220 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2269 : (z 217 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 103 = true))
    : (z 345 = true) ∨ ¬ (z 97 = true) ∨ (z 96 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 109 = true) ∨ (z 110 = true) ∨ (z 111 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 344 = true) ∨ ¬ (z 286 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit287 : (z 287 = true) := by
    simpa [neg23] using c3126
  have unit343 : (z 343 = true) := by
    simpa [neg22, neg0] using c97
  have unit341 : ¬ (z 341 = true) := by
    simpa [neg0, neg20, neg23] using c2846
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg0, neg11, neg12] using c1646
  have unit342 : (z 342 = true) := by
    simpa [neg23, unit343, unit287] using c43
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, neg18, neg20] using c2788
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit319, neg10] using c1692
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, neg9, neg11] using c1688
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit284 : (z 284 = true) := by
    simpa [neg20, unit342, neg21] using c2839
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit283, neg16, neg18] using c2730
  have unit321 : (z 321 = true) := by
    simpa [unit320, unit319] using c1741
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit320, neg5, neg8] using c1738
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit263, neg7, neg9] using c1730
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit226 : (z 226 = true) := by
    simpa [neg18, unit284, neg19] using c2781
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c1783
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit264, unit320, unit321] using c1794
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit264, neg6, neg5] using c1780
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit168 : (z 168 = true) := by
    simpa [neg16, unit226, neg17] using c2723
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, unit321] using c1842
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit208, unit264, unit265] using c1836
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c1825
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit208, neg4, neg6] using c1822
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit337 : ¬ (z 337 = true) := by
    simpa [neg22, unit281, unit339] using c2646
  have unit167 : (z 167 = true) := by
    simpa [neg15, unit168, neg16] using c2670
  have unit166 : (z 166 = true) := by
    simpa [neg14, unit167, unit168] using c2620
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit324 : (z 324 = true) := by
    simpa [unit323, unit322] using c1891
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c1884
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit152, unit208, unit209] using c1878
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit152, neg3] using c1868
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit222 : (z 222 = true) := by
    simpa [unit280, unit224, unit166] using c2577
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg14, neg13, unit166] using c2566
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit266] using c1933
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit267, unit323, unit324] using c1944
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit155 : (z 155 = true) := by
    simpa [unit211, unit153, neg1] using c1969
  have unit154 : (z 154 = true) := by
    simpa [unit153, unit152] using c1917
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, neg13] using c2510
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit325, unit324] using c1992
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit211, unit267, unit268] using c1986
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit212, unit154] using c2024
  have unit213 : (z 213 = true) := by
    simpa [unit269, unit211, unit155] using c2027
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg2, neg1, unit154] using c1965
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit163 : (z 163 = true) := by
    simpa [unit107, unit164, unit165] using c2470
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit326, unit212, unit268] using c2038
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit213, unit155] using c2074
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit270, unit156, unit212] using c2080
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit98, neg1] using c2010
  have unit100 : (z 100 = true) := by
    simpa [unit99, unit98] using c2059
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit220, unit106, unit164] using c2422
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit163] using c2416
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit214, unit100, unit156] using c2122
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit162, unit220, unit219] using c2379
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c2168
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  simpa [unit217, unit159, unit161, unit103] using c2269

theorem derive57_3220 (z : ℕ → Bool)
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c3211 : (z 177 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 234 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c619 : (z 184 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 70 = true))
    (c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c922 : (z 190 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1069 : (z 193 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 79 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true))
    (c3051 : (z 251 = true) ∨ ¬ (z 313 = true) ∨ (z 249 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true))
    (c1222 : (z 196 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c1369 : (z 199 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 85 = true))
    (c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1459 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1515 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 89 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1560 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1609 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1621 : (z 90 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c1665 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 92 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1710 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1721 : (z 92 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1759 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c1771 : (z 93 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c1815 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 95 = true))
    (c1860 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c3219 : (z 345 = true) ∨ ¬ (z 97 = true) ∨ (z 96 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 109 = true) ∨ (z 110 = true) ∨ (z 111 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 344 = true) ∨ ¬ (z 286 = true))
    (c302 : (z 291 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c1648 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 317 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c1969 : (z 211 = true) ∨ (z 153 = true) ∨ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2569 : (z 223 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1965 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 98 = true))
    (c3056 : (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 295 = true) ∨ (z 294 = true) ∨ (z 236 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2021 : (z 98 = true) ∨ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2071 : (z 99 = true) ∨ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c3172 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 275 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    : (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ (z 233 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 182 = true) ∨ (z 236 = true) ∨ (z 181 = true) ∨ ¬ (z 121 = true) ∨ (z 177 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg4, neg6] using c234
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg4] using c183
  have unit178 : (z 178 = true) := by
    simpa [neg12, neg13] using c275
  have unit120 : (z 120 = true) := by
    simpa [neg11, unit178, neg7] using c323
  have unit175 : (z 175 = true) := by
    simpa [neg13, neg12] using c225
  have unit286 : (z 286 = true) := by
    simpa [neg0] using c2857
  have unit290 : (z 290 = true) := by
    simpa [neg0, neg1] using c241
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, neg1] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, unit290] using c192
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg1, unit290] using c292
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit293 : (z 293 = true) := by
    simpa [unit292, neg1] using c341
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg9, unit292, unit293] using c394
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg12, neg10, unit174, neg6, unit292, neg1, neg4, neg13] using c3211
  have unit118 : (z 118 = true) := by
    simpa [neg13, unit175, unit174] using c179
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg13, unit118, unit120] using c222
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit229, unit173] using c27
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit175, unit119] using c173
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg12, unit119, neg11] using c272
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg3, unit295, unit296] using c544
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit174, unit118] using c123
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c259
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, neg11] using c315
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit173, unit117] using c71
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c360
  have unit67 : (z 67 = true) := by
    simpa [unit65, unit64] using c3177
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit124 : (z 124 = true) := by
    simpa [unit66, neg5, neg7] using c421
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit124] using c465
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg10, unit67, neg5] using c472
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit228, unit115] using c2823
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c510
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit125, neg10, neg8] using c528
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit227, unit171] using c2773
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c559
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit127] using c615
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit183, neg3, neg2] using c586
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, neg8] using c576
  have unit185 : (z 185 = true) := by
    simpa [unit241, unit183, unit127] using c627
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit128 : (z 128 = true) := by
    simpa [unit184, unit126, unit70] using c619
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c660
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg2] using c634
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, unit127] using c674
  have unit130 : (z 130 = true) := by
    simpa [unit72, unit129, unit128] using c721
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit184, unit128] using c677
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, unit183, unit301, unit242] using c2915
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit245, unit131, unit187] using c830
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, unit246, unit247] using c936
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit190, unit76, unit132] using c922
  have unit79 : (z 79 = true) := by
    simpa [unit78, unit77] using c1009
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit134, unit190, unit191] using c978
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit137 : (z 137 = true) := by
    simpa [unit193, unit135, unit79] using c1069
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit78, unit79, unit136] using c1065
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit194, unit136] using c1124
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : (z 195 = true) := by
    simpa [unit251, unit193, unit137] using c1127
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit249, unit306, unit307, unit186, unit189, unit248, unit245] using c3051
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit80, unit79] using c1110
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit252, unit138, unit194] using c1180
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit195, unit137] using c1174
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1159
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, unit139] using c1215
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit196, unit82, unit138] using c1222
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit83, unit82] using c1260
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit85 : (z 85 = true) := by
    simpa [unit84, unit83] using c1309
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit254, unit198] using c1335
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit141, unit197, unit198] using c1328
  have unit143 : (z 143 = true) := by
    simpa [unit199, unit141, unit85] using c1369
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit84, unit85, unit142] using c1365
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit199, unit255, unit256] using c1386
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit86, unit85] using c1410
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit86] using c1459
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit200, unit144] using c1477
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, unit145] using c1515
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit89, unit88] using c1560
  have unit91 : (z 91 = true) := by
    simpa [unit90, unit89] using c1609
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit318 : (z 318 = true) := by
    simpa [unit344, unit316, unit260] using c1593
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit148 : (z 148 = true) := by
    simpa [unit90, unit147, unit146] using c1621
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit90, unit91, unit148] using c1665
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit92, unit91] using c1710
  have unit150 : (z 150 = true) := by
    simpa [unit92, unit149, unit148] using c1721
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit94 : (z 94 = true) := by
    simpa [unit93, unit92] using c1759
  have unit151 : (z 151 = true) := by
    simpa [unit93, unit150, unit149] using c1771
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit93, unit94, unit151] using c1815
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit95, unit94] using c1860
  have unit97 : (z 97 = true) := by
    simpa [unit96, unit95] using c1909
  have unit345 : (z 345 = true) := by
    simpa [unit97, unit96, unit151, unit94, unit206, unit150, unit149, unit262, unit205, unit318, unit261, unit317, unit109, unit110, unit111, unit169, unit170, unit227, unit228, unit285, unit229, unit344, unit286] using c3219
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg1, unit344, unit345] using c302
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit345, unit317] using c1648
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit343, unit262, unit318] using c1696
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit320, unit319] using c1742
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit320, unit206, unit262] using c1738
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit263, unit205] using c1732
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, unit227, unit285] using c2788
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit284, unit170, unit228] using c2780
  have unit322 : (z 322 = true) := by
    simpa [unit321, unit320] using c1791
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c1784
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit264, unit150, unit206] using c1780
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit283, unit169, unit227] using c2730
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit226, unit112, unit170] using c2722
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit265, unit321, unit322] using c1844
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c1833
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit265, unit151, unit207] using c1830
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit208, unit94, unit150] using c1822
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit323, unit322] using c1892
  have unit325 : (z 325 = true) := by
    simpa [unit324, unit323] using c1941
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit209, unit265, unit266] using c1886
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c1875
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit152, unit151] using c1868
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, unit225, unit224] using c2629
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c1934
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c1983
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit153, unit209, unit210] using c1928
  have unit155 : (z 155 = true) := by
    simpa [unit211, unit153, unit97] using c1969
  have unit154 : (z 154 = true) := by
    simpa [unit153, unit152] using c1917
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit165 : (z 165 = true) := by
    simpa [unit223, unit167, unit109] using c2569
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit344, unit269, unit325] using c2046
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c1976
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit96, unit97, unit154] using c1965
  have unit164 : (z 164 = true) := by
    simpa [unit307, unit308, unit186, unit189, unit248, unit245, unit295, unit294, neg9, unit165, neg1, neg4, unit232, unit175, unit174, unit173, unit172, unit170, unit227, unit226, unit167, unit343, unit344, unit345] using c3056
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c2025
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit212, unit268, unit269] using c2036
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit98, unit97] using c2010
  have unit156 : (z 156 = true) := by
    simpa [unit98, unit155, unit154] using c2021
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit327, unit213, unit269] using c2088
  have unit157 : (z 157 = true) := by
    simpa [unit99, unit156, unit155] using c2071
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c2133
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit271, unit157, unit213] using c2130
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit275] using c3172
  simpa [unit215, unit271, unit272, unit273] using c2186

theorem derive57_3221 (z : ℕ → Bool)
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c3220 : (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ (z 233 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 182 = true) ∨ (z 236 = true) ∨ (z 181 = true) ∨ ¬ (z 121 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    : (z 291 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ (z 233 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 182 = true) ∨ (z 236 = true) ∨ (z 181 = true) ∨ ¬ (z 121 = true) ∨ (z 177 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg3, neg5] using c234
  have unit289 : (z 289 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3220
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg3, neg0, unit289] using c245
  simpa [unit232, unit290, unit289, unit288] using c195

theorem derive57_3222 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c29 : (z 229 = true) ∨ (z 285 = true) ∨ (z 230 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit288 : (z 288 = true) := by
    simpa [neg3] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg3] using c2858
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg2, neg1, neg0] using c287
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, neg0] using c234
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c183
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit232, unit231, unit288] using c140
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c82
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit230, unit286, unit288] using c92
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit230] using c29
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit287, unit288, neg3] using c147
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit341 : (z 341 = true) := by
    simpa [unit345, unit286, unit285] using c2843
  simpa [unit342, neg3, unit341] using c3131

theorem derive57_3224 (z : ℕ → Bool)
    (c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 233 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit290 : (z 290 = true) := by
    simpa [neg2, neg3] using c242
  have unit288 : (z 288 = true) := by
    simpa [neg2] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg2] using c2858
  have unit344 : (z 344 = true) := by
    simpa [neg0, neg2, neg3] using c246
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg1] using c284
  have unit232 : (z 232 = true) := by
    simpa [neg0, unit290, unit234] using c239
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit343 : (z 343 = true) := by
    simpa [unit232, unit288, unit290] using c196
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit287, unit288, neg2] using c147
  simpa [unit345, unit344, unit343] using c150

theorem derive57_3226 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    : ¬ (z 232 = true) ∨ (z 233 = true) ∨ ¬ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit288 : (z 288 = true) := by
    simpa [neg2] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg2] using c2858
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg1, neg0, neg2] using c190
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, neg0] using c134
  have unit287 : (z 287 = true) := by
    simpa [unit231, unit288, neg2] using c144
  simpa [unit230, unit286, unit287, unit288] using c92

theorem derive57_3227 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3226 : ¬ (z 232 = true) ∨ (z 233 = true) ∨ ¬ (z 289 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c29 : (z 229 = true) ∨ (z 285 = true) ∨ (z 230 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    : (z 233 = true) ∨ ¬ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit288 : (z 288 = true) := by
    simpa [neg1] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg1] using c2858
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg1] using c3226
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg0] using c183
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit232, unit231, unit288] using c140
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c82
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit230, unit286, unit288] using c92
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit230] using c29
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit287, unit288, neg1] using c147
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit341 : (z 341 = true) := by
    simpa [unit345, unit286, unit285] using c2843
  simpa [unit342, neg1, unit341] using c3131

theorem derive57_3228 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c3224 : ¬ (z 233 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c290 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 233 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    : ¬ (z 289 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0] using c2858
  have unit288 : (z 288 = true) := by
    simpa [neg0] using c3077
  have unit290 : (z 290 = true) := by
    simpa [neg0, neg1] using c242
  have unit233 : (z 233 = true) := by
    simpa [neg0] using c3227
  have unit344 : (z 344 = true) := by
    simpa [unit233, neg0, neg1] using c246
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, neg0, neg1] using c3224
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, neg1, unit233] using c290
  have unit231 : (z 231 = true) := by
    simpa [unit287, unit288, neg0] using c144
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit234, unit233, unit290] using c240
  simpa [unit232, unit231, unit233] using c184

theorem derive57_3229 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c2844 : (z 285 = true) ∨ (z 341 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 286 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c295 : (z 234 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c2643 : (z 344 = true) ∨ (z 337 = true) ∨ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c2594 : (z 280 = true) ∨ (z 336 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 338 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c2544 : (z 279 = true) ∨ (z 335 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 337 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c595 : (z 240 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2340 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 274 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c2294 : (z 274 = true) ∨ (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 332 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2244 : (z 273 = true) ∨ (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 331 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true))
    (c895 : (z 246 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2043 : (z 344 = true) ∨ (z 325 = true) ∨ (z 327 = true) ∨ ¬ (z 269 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1994 : (z 268 = true) ∨ (z 324 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 326 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    (c1143 : (z 344 = true) ∨ (z 307 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1944 : (z 267 = true) ∨ (z 323 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 325 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1195 : (z 252 = true) ∨ (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1644 : (z 261 = true) ∨ (z 317 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 319 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg0, neg1] using c184
  have unit230 : (z 230 = true) := by
    simpa [unit231, neg0] using c133
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit231, unit289, unit287] using c145
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit229, unit230] using c30
  have unit342 : (z 342 = true) := by
    simpa [unit229, unit286, unit287] using c40
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit288, unit287, unit286] using c96
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit288] using c191
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit341 : (z 341 = true) := by
    simpa [unit285, unit342, unit286] using c2844
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg1, unit290] using c239
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit285, unit284, unit341] using c2790
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit344, unit284, unit342] using c2796
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit292 : (z 292 = true) := by
    simpa [unit234, neg2, unit290] using c295
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, neg1] using c284
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit340, unit341] using c2742
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit293 : (z 293 = true) := by
    simpa [unit235, unit292, neg2] using c345
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c333
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit337 : (z 337 = true) := by
    simpa [unit344, unit339, unit281] using c2643
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit344, unit236, unit292] using c396
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit235, unit236, unit293] using c389
  have unit336 : (z 336 = true) := by
    simpa [unit280, unit337, unit338] using c2594
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit335 : (z 335 = true) := by
    simpa [unit279, unit336, unit337] using c2544
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit344, unit278, unit336] using c2496
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit297 : (z 297 = true) := by
    simpa [unit344, unit295, unit239] using c543
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit298 : (z 298 = true) := by
    simpa [unit240, unit297, unit296] using c595
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit276, unit275, unit332] using c2340
  have unit299 : (z 299 = true) := by
    simpa [unit241, unit298, unit297] using c645
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit344, unit242, unit298] using c696
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, unit242, unit299] using c689
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit241, unit299] using c3091
  have unit330 : (z 330 = true) := by
    simpa [unit274, unit331, unit332] using c2294
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit302] using c839
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : (z 329 = true) := by
    simpa [unit273, unit330, unit331] using c2244
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit273, unit272, unit329] using c2190
  have unit304 : (z 304 = true) := by
    simpa [unit246, unit303, unit302] using c895
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : (z 305 = true) := by
    simpa [unit247, unit304, unit303] using c945
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit344, unit248, unit304] using c996
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit325 : (z 325 = true) := by
    simpa [unit344, unit327, unit269] using c2043
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit324 : (z 324 = true) := by
    simpa [unit268, unit325, unit326] using c1994
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit250, unit251, unit308] using c1139
  have unit309 : (z 309 = true) := by
    simpa [unit344, unit307, unit251] using c1143
  have unit323 : (z 323 = true) := by
    simpa [unit267, unit324, unit325] using c1944
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, unit324] using c1896
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit310 : (z 310 = true) := by
    simpa [unit252, unit309, unit308] using c1195
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, unit323] using c1842
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit311 : (z 311 = true) := by
    simpa [unit253, unit310, unit309] using c1245
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit344, unit254, unit310] using c1296
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit322] using c1791
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit312, unit311] using c1342
  have unit319 : (z 319 = true) := by
    simpa [unit344, unit321, unit263] using c1743
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit320] using c1740
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit318 : (z 318 = true) := by
    simpa [unit262, unit319, unit320] using c1694
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c1633
  have unit317 : (z 317 = true) := by
    simpa [unit261, unit318, unit319] using c1644
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit344, unit260, unit318] using c1596
  simpa [unit316, unit315, unit317] using c1542

theorem derive57_3230 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c296 : (z 345 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c3106 : (z 293 = true) ∨ (z 295 = true) ∨ (z 240 = true) ∨ (z 296 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c3102 : ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 343 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2543 : (z 345 = true) ∨ (z 335 = true) ∨ (z 337 = true) ∨ ¬ (z 279 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2297 : (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 332 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c2868 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1889 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 267 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1248 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 309 = true))
    (c1786 : (z 207 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1739 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 264 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true))
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1625 : (z 204 = true) ∨ (z 203 = true) ∨ (z 205 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    : ¬ (z 342 = true) ∨ ¬ (z 182 = true) ∨ (z 181 = true) ∨ ¬ (z 224 = true) ∨ (z 225 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true) ∨ (z 288 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg13] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [neg12, unit287, unit286] using c93
  have unit285 : (z 285 = true) := by
    simpa [neg9, unit286, unit230] using c35
  have unit290 : (z 290 = true) := by
    simpa [unit289, neg12] using c191
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg12, unit287, unit286] using c96
  have unit343 : (z 343 = true) := by
    simpa [neg9, neg0, unit287] using c42
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit344, neg7, neg0] using c2796
  have unit345 : ¬ (z 345 = true) := by
    simpa [neg12, unit344, unit343] using c152
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit345, neg11, unit290] using c296
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg13] using c342
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, neg5] using c393
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, neg8, unit285] using c2788
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit293, neg6, neg10] using c388
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit237, unit293, unit294] using c444
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, neg7] using c2734
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, neg5] using c434
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit240 : (z 240 = true) := by
    simpa [unit293, unit295, unit296, unit345, unit344] using c3106
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit298 : (z 298 = true) := by
    simpa [unit345, unit296, unit240] using c593
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg4, neg3, unit281] using c2632
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, neg3] using c2635
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg2, neg1, unit239] using c531
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit343] using c3102
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit297, unit239] using c590
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, neg3] using c2576
  have unit279 : (z 279 = true) := by
    simpa [unit223, unit280, unit281] using c2586
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, neg1] using c576
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit335 : (z 335 = true) := by
    simpa [unit345, unit337, unit279] using c2543
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit344, unit242, unit298] using c696
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit344, unit278, unit336] using c2496
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit222, unit221, unit278] using c2482
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit244 : (z 244 = true) := by
    simpa [unit186, unit243, unit242] using c737
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit276 : (z 276 = true) := by
    simpa [unit220, unit277, unit278] using c2436
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit218, unit275] using c2332
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit343, unit332] using c2297
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit217] using c2225
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit245] using c831
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit216, unit215, unit272] using c2182
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit248 : (z 248 = true) := by
    simpa [unit190, unit247, unit246] using c937
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit248] using c981
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit268 : (z 268 = true) := by
    simpa [unit326, unit270, unit212] using c2035
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit213, unit212, unit269] using c2032
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit266 : (z 266 = true) := by
    simpa [unit214, unit215, unit268, unit269] using c2868
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit267 : (z 267 = true) := by
    simpa [unit211, unit268, unit269] using c1986
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, unit324] using c1896
  have unit323 : (z 323 = true) := by
    simpa [unit345, unit325, unit267] using c1943
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit210, unit209, unit266] using c1882
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, unit323] using c1842
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit323, unit267] using c1889
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c1826
  have unit253 : (z 253 = true) := by
    simpa [unit195, unit252, unit251] using c1187
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit193] using c3048
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit322] using c1791
  have unit264 : (z 264 = true) := by
    simpa [unit208, unit265, unit266] using c1836
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit208] using c1775
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit254 : (z 254 = true) := by
    simpa [unit196, unit253, unit252] using c1237
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit343, unit309] using c1248
  have unit263 : (z 263 = true) := by
    simpa [unit207, unit264, unit265] using c1786
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit254] using c1281
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit344, unit254, unit310] using c1296
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit319 : (z 319 = true) := by
    simpa [unit344, unit321, unit263] using c1743
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit320, unit264] using c1739
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit207, unit206, unit263] using c1732
  have unit256 : (z 256 = true) := by
    simpa [unit198, unit255, unit254] using c1337
  have unit257 : (z 257 = true) := by
    simpa [unit199, unit256, unit255] using c1387
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit312, unit311] using c1342
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit319, unit263] using c1689
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit205, unit206] using c1676
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit345, unit261, unit319] using c1646
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit205] using c1625
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  simpa [unit317, unit203, unit259, unit261] using c1588

theorem derive57_3231 (z : ℕ → Bool)
    (c3229 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c290 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 233 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c3230 : ¬ (z 342 = true) ∨ ¬ (z 182 = true) ∨ (z 181 = true) ∨ ¬ (z 224 = true) ∨ (z 225 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true) ∨ (z 288 = true) ∨ ¬ (z 291 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c3065 : ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 345 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3105 : (z 289 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ (z 296 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c3138 : (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    : (z 288 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit232 : (z 232 = true) := by
    simpa [neg1, neg2] using c3229
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg0, unit287, unit286] using c96
  have unit290 : (z 290 = true) := by
    simpa [unit289, neg0] using c191
  have unit230 : (z 230 = true) := by
    simpa [neg0, unit287, unit286] using c93
  have unit234 : (z 234 = true) := by
    simpa [neg1, unit290, unit232] using c240
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg0, unit230, unit232] using c138
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit232] using c134
  have unit235 : (z 235 = true) := by
    simpa [unit234, neg2, neg1] using c290
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit289, unit231, neg1] using c188
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c175
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, neg1] using c231
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c276
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit284 : (z 284 = true) := by
    simpa [unit228, unit285, unit229] using c2836
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, unit234] using c337
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit182, unit181, unit224, unit225, unit236, unit179, unit284, unit227, unit229, unit235, unit234, neg0, neg2] using c3230
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit342, unit286, unit287] using c43
  have unit345 : (z 345 = true) := by
    simpa [unit343, unit344] using c45
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit343, unit235, neg2] using c346
  have unit292 : (z 292 = true) := by
    simpa [neg2, unit345] using c3065
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit293, unit179, unit235] using c388
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit239] using c531
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit240 : (z 240 = true) := by
    simpa [unit289, unit234, unit290, neg2, unit237, unit296] using c3105
  have unit241 : (z 241 = true) := by
    simpa [unit183, unit240, unit239] using c587
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit299 : (z 299 = true) := by
    simpa [unit343, unit297, unit241] using c643
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit344, unit242, unit298] using c696
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit244 : (z 244 = true) := by
    simpa [unit186, unit243, unit242] using c737
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit245] using c831
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  simpa [unit189, unit246, unit245, unit343, unit344] using c3138

theorem derive57_3232 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3231 : (z 288 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c3229 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c253 : (z 290 = true) ∨ (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c290 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 233 = true))
    (c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c340 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 234 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c698 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 298 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c2347 : (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 333 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c987 : (z 191 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1993 : (z 343 = true) ∨ (z 324 = true) ∨ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1939 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 268 = true))
    (c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1739 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 264 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    : ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit288 : (z 288 = true) := by
    simpa [neg1, neg2] using c3231
  have unit232 : (z 232 = true) := by
    simpa [neg1, neg2] using c3229
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit289, unit288] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit290, unit345, unit344] using c253
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit289, unit231, neg1] using c188
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit290, unit232, neg0] using c238
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg2, neg1] using c290
  have unit292 : (z 292 = true) := by
    simpa [unit345, unit290, neg0] using c293
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit176] using c175
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c225
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit343, unit235, neg2] using c346
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit292, neg0] using c340
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit175, unit174, unit231] using c132
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, neg0] using c281
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit173, unit174] using c74
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit237 : (z 237 = true) := by
    simpa [unit179, unit236, unit235] using c387
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit237] using c431
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit180, unit236] using c438
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit237] using c484
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, unit240] using c581
  have unit298 : (z 298 = true) := by
    simpa [unit345, unit296, unit240] using c593
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit281 : (z 281 = true) := by
    simpa [unit339, unit283, unit225] using c2685
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit241 : (z 241 = true) := by
    simpa [unit297, unit239, unit183] using c585
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit280 : (z 280 = true) := by
    simpa [unit224, unit281, unit282] using c2636
  have unit299 : (z 299 = true) := by
    simpa [unit343, unit297, unit241] using c643
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : (z 336 = true) := by
    simpa [unit343, unit338, unit280] using c2593
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit344, unit298] using c698
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit277 : (z 277 = true) := by
    simpa [unit221, unit278, unit279] using c2486
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit276 : (z 276 = true) := by
    simpa [unit220, unit277, unit278] using c2436
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit332 : (z 332 = true) := by
    simpa [unit345, unit334, unit276] using c2393
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit274 : (z 274 = true) := by
    simpa [unit218, unit275, unit276] using c2336
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : (z 304 = true) := by
    simpa [unit345, unit302, unit246] using c893
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit344, unit333] using c2347
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit343, unit274, unit332] using c2296
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit343, unit247, unit303] using c946
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit273] using c2232
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit249 : (z 249 = true) := by
    simpa [unit191, unit248, unit247] using c987
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit269 : (z 269 = true) := by
    simpa [unit327, unit271, unit213] using c2085
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit270] using c2082
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit251, unit195] using c1185
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit268 : (z 268 = true) := by
    simpa [unit212, unit269, unit270] using c2036
  have unit311 : (z 311 = true) := by
    simpa [unit343, unit309, unit253] using c1243
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : (z 267 = true) := by
    simpa [unit211, unit268, unit269] using c1986
  have unit324 : (z 324 = true) := by
    simpa [unit343, unit326, unit268] using c1993
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit344, unit310] using c1298
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit267] using c1932
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit324, unit268] using c1939
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit345, unit267, unit325] using c1946
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit345, unit255, unit311] using c1346
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit254] using c1340
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit343, unit256, unit312] using c1396
  have unit265 : (z 265 = true) := by
    simpa [unit209, unit266, unit267] using c1886
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit257 : (z 257 = true) := by
    simpa [unit199, unit256, unit255] using c1387
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit321 : (z 321 = true) := by
    simpa [unit343, unit323, unit265] using c1843
  have unit264 : (z 264 = true) := by
    simpa [unit208, unit265, unit266] using c1836
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit258 : (z 258 = true) := by
    simpa [unit200, unit257, unit256] using c1437
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit321, unit265] using c1789
  have unit320 : (z 320 = true) := by
    simpa [unit345, unit322, unit264] using c1793
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit258] using c1481
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit343, unit259, unit315] using c1546
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit320, unit264] using c1739
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c1526
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c1575
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  simpa [unit318, unit204, unit260, unit262] using c1638

theorem derive57_3233 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3229 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c3231 : (z 288 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c253 : (z 290 = true) ∨ (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c3232 : ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c443 : (z 345 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 237 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2876 : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c2875 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c848 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 301 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c3073 : (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2286 : (z 217 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c2197 : (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2086 : (z 213 = true) ∨ (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    : ¬ (z 233 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit232 : (z 232 = true) := by
    simpa [neg0, neg1] using c3229
  have unit288 : (z 288 = true) := by
    simpa [neg0, neg1] using c3231
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit289, unit288] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit289, unit231, neg0] using c188
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit290, unit345, unit344] using c253
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg1] using c3232
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit234, unit290, neg1] using c294
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, neg0] using c284
  have unit176 : (z 176 = true) := by
    simpa [unit234, neg0, unit232] using c237
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg1] using c342
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c333
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, neg0] using c231
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c176
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c276
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit235, unit179] using c385
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit284 : (z 284 = true) := by
    simpa [unit228, unit285, unit229] using c2836
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit238 : (z 238 = true) := by
    simpa [unit180, unit237, unit236] using c437
  have unit295 : (z 295 = true) := by
    simpa [unit345, unit293, unit237] using c443
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, unit227, unit285] using c2788
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit284, unit283, unit285, unit229, unit342] using c2876
  have unit239 : (z 239 = true) := by
    simpa [unit181, unit238, unit237] using c487
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit239] using c531
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit296, unit182, unit238] using c538
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit280 : (z 280 = true) := by
    simpa [unit225, unit281, unit283, unit338, unit285, unit229, unit342] using c2875
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit225, unit224, unit281] using c2632
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : (z 336 = true) := by
    simpa [unit343, unit338, unit280] using c2593
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit243 : (z 243 = true) := by
    simpa [unit299, unit241, unit185] using c685
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit244 : (z 244 = true) := by
    simpa [unit186, unit243, unit242] using c737
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit222, unit221, unit278] using c2482
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit302 : (z 302 = true) := by
    simpa [unit343, unit300, unit244] using c793
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit344, unit301] using c848
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit186, unit241, unit243, unit245, unit244] using c3073
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit218, unit275] using c2332
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit273 : (z 273 = true) := by
    simpa [unit217, unit274, unit275] using c2286
  have unit330 : (z 330 = true) := by
    simpa [unit343, unit332, unit274] using c2293
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit217] using c2225
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit343, unit247, unit303] using c946
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit248 : (z 248 = true) := by
    simpa [unit190, unit247, unit246] using c937
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit216, unit215, unit272] using c2182
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit248] using c981
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit344, unit330] using c2197
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit270 : (z 270 = true) := by
    simpa [unit214, unit271, unit272] using c2136
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit343, unit271, unit329] using c2146
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit269 : (z 269 = true) := by
    simpa [unit213, unit270, unit271] using c2086
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit213, unit212, unit269] using c2032
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit326, unit212, unit270] using c2038
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit193] using c3048
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit343, unit253, unit309] using c1246
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit265 : (z 265 = true) := by
    simpa [unit323, unit267, unit209] using c1885
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit210, unit209, unit266] using c1882
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit254] using c1281
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit321 : (z 321 = true) := by
    simpa [unit343, unit323, unit265] using c1843
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c1826
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit321, unit265] using c1789
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit345, unit264, unit322] using c1796
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit208] using c1775
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit320, unit321] using c1742
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit320, unit206, unit264] using c1738
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit259 : (z 259 = true) := by
    simpa [unit201, unit258, unit257] using c1487
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit320] using c1691
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit317 : (z 317 = true) := by
    simpa [unit343, unit315, unit259] using c1543
  simpa [unit261, unit319, unit318, unit317] using c1645

theorem derive57_3234 (z : ℕ → Bool)
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c443 : (z 345 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 237 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c698 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 298 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2739 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 284 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c987 : (z 191 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2347 : (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 333 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    : ¬ (z 238 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 340 = true) ∨ (z 341 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 285 = true) ∨ (z 343 = true) ∨ (z 293 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit237 : (z 237 = true) := by
    simpa [neg2, neg0] using c434
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg7, neg0, neg5] using c496
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg8, neg11, unit237] using c388
  have unit295 : (z 295 = true) := by
    simpa [neg14, neg8, unit237] using c443
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, neg1] using c376
  have unit181 : (z 181 = true) := by
    simpa [unit179, neg1] using c3218
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit179, neg1, neg11] using c332
  have unit239 : (z 239 = true) := by
    simpa [neg0, unit295, unit237] using c490
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, neg0] using c481
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, neg1] using c276
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, neg0] using c537
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit176, neg12, neg13] using c182
  have unit241 : (z 241 = true) := by
    simpa [unit183, unit240, unit239] using c587
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, neg12] using c126
  have unit299 : (z 299 = true) := by
    simpa [neg7, unit297, unit241] using c643
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit300 : (z 300 = true) := by
    simpa [unit299, neg10, unit298] using c698
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, neg9] using c28
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg14, unit243, unit299] using c746
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit284 : (z 284 = true) := by
    simpa [unit228, neg6, neg9] using c2836
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit301, unit187, unit243] using c788
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit283 : (z 283 = true) := by
    simpa [unit227, unit284, neg6] using c2786
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit339 : (z 339 = true) := by
    simpa [neg7, neg4, unit283] using c2743
  have unit282 : (z 282 = true) := by
    simpa [unit283, neg3, unit284] using c2739
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, unit302, unit303] using c894
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit339, unit283] using c2689
  have unit338 : ¬ (z 338 = true) := by
    simpa [neg14, unit282, neg3] using c2696
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit248 : (z 248 = true) := by
    simpa [unit304, unit246, unit190] using c935
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, unit247] using c931
  have unit280 : (z 280 = true) := by
    simpa [unit224, unit281, unit282] using c2636
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit249 : (z 249 = true) := by
    simpa [unit191, unit248, unit247] using c987
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit189] using c2958
  have unit336 : (z 336 = true) := by
    simpa [neg7, unit338, unit280] using c2593
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit307 : (z 307 = true) := by
    simpa [neg14, unit305, unit249] using c1043
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit279, unit337, unit336] using c2545
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit307, unit249] using c1090
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg7, unit250, unit306] using c1096
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit252 : (z 252 = true) := by
    simpa [unit194, unit251, unit250] using c1137
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit253 : (z 253 = true) := by
    simpa [unit195, unit252, unit251] using c1187
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit332 : (z 332 = true) := by
    simpa [neg14, unit334, unit276] using c2393
  have unit311 : (z 311 = true) := by
    simpa [neg7, unit309, unit253] using c1243
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit331 : (z 331 = true) := by
    simpa [unit332, neg10, unit333] using c2347
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : (z 312 = true) := by
    simpa [unit311, neg10, unit310] using c1298
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg7, unit274, unit332] using c2296
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit218, unit217, unit274] using c2282
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg14, unit255, unit311] using c1346
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit254] using c1340
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg7, unit256, unit312] using c1396
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit313, unit199, unit255] using c1388
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, unit256] using c1381
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg14, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c2175
  have unit271 : (z 271 = true) := by
    simpa [unit215, unit272, unit273] using c2186
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit259] using c1531
  have unit327 : (z 327 = true) := by
    simpa [neg7, unit329, unit271] using c2143
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit271] using c2132
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg7, unit259, unit315] using c1546
  have unit261 : (z 261 = true) := by
    simpa [unit203, unit260, unit259] using c1587
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg14, unit270, unit328] using c2096
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit316] using c1591
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit319 : (z 319 = true) := by
    simpa [neg14, unit317, unit261] using c1643
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit268 : (z 268 = true) := by
    simpa [unit212, unit269, unit270] using c2036
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg7, unit262, unit318] using c1696
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit320, unit319] using c1742
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  simpa [neg7, unit321, unit323, unit265] using c1843

theorem derive57_3235 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3233 : ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c352 : (z 292 = true) ∨ (z 345 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c3234 : ¬ (z 238 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 340 = true) ∨ (z 341 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 285 = true) ∨ (z 343 = true) ∨ (z 293 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ (z 345 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c429 : (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c480 : (z 238 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c879 : (z 132 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true))
    (c2888 : (z 219 = true) ∨ ¬ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2028 : (z 155 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    : ¬ (z 236 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg2] using c3233
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit233, unit289, neg2] using c244
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, neg1] using c139
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, neg1] using c234
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit234, unit290, neg2] using c294
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit292, unit345, unit344] using c352
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg2] using c342
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit175 : (z 175 = true) := by
    simpa [unit233, neg1, unit231] using c187
  have unit178 : (z 178 = true) := by
    simpa [unit234, unit235, neg0] using c336
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit178, neg0, unit340, unit341, unit294, unit285, unit343, unit293, unit229, unit344, unit235, unit175, neg1, unit345] using c3234
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit294, neg0] using c440
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit179 : (z 179 = true) := by
    simpa [unit237, neg0, unit235] using c387
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit237, unit293, unit294] using c444
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit235, unit179] using c331
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg0, unit178] using c382
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit177] using c226
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit233, unit175, unit177] using c230
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg1, unit176] using c181
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit234, unit176, unit178] using c280
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c267
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c217
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit178] using c323
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit229, unit173] using c27
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit175] using c174
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c118
  have unit181 : (z 181 = true) := by
    simpa [unit123, unit180, unit179] using c429
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit238, unit124, unit180] using c480
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit181] using c473
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit182, unit238, unit239] using c536
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit116, unit115, unit172] using c20
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit240, unit296, unit297] using c594
  have unit185 : (z 185 = true) := by
    simpa [unit241, unit183, unit127] using c627
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit184] using c623
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit115] using c2818
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit242, unit184] using c682
  have unit243 : (z 243 = true) := by
    simpa [unit299, unit241, unit185] using c685
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit226 : (z 226 = true) := by
    simpa [unit170, unit227, unit228] using c2778
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit187] using c773
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit283, unit169, unit227] using c2730
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit343, unit244, unit300] using c796
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit302, unit188, unit244] using c838
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit190 : (z 190 = true) := by
    simpa [unit132, unit189, unit188] using c879
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit190] using c923
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit247, unit133, unit189] using c930
  have unit222 : (z 222 = true) := by
    simpa [unit280, unit224, unit166] using c2577
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, unit247, unit248] using c986
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c976
  have unit221 : (z 221 = true) := by
    simpa [unit165, unit222, unit223] using c2528
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit220 : (z 220 = true) := by
    simpa [unit164, unit221, unit222] using c2478
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit220] using c2424
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit192, unit136] using c1077
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit193] using c1073
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit309, unit195, unit251] using c1188
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit252, unit194] using c1182
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit196] using c1223
  have unit216 : (z 216 = true) := by
    simpa [unit219, unit217, unit275, unit274, unit277, unit280, unit335, unit283, unit338, unit339, unit285, unit229, unit342] using c2888
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit160, unit217] using c2274
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit253, unit139, unit195] using c1230
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit313 : (z 313 = true) := by
    simpa [unit345, unit311, unit255] using c1343
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, unit199] using c1373
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, unit214] using c2124
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit271 : (z 271 = true) := by
    simpa [unit329, unit273, unit215] using c2185
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit327 : (z 327 = true) := by
    simpa [unit343, unit329, unit271] using c2143
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit201 : (z 201 = true) := by
    simpa [unit143, unit200, unit199] using c1429
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit211 : (z 211 = true) := by
    simpa [unit155, unit212, unit213] using c2028
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit326, unit212, unit270] using c2038
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit154, unit212] using c1980
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit317 : (z 317 = true) := by
    simpa [unit343, unit315, unit259] using c1543
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit209, unit267, unit266] using c1887
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit345, unit261, unit317] using c1646
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  simpa [unit264, unit263, unit265] using c1783

theorem derive57_3236 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3233 : ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c352 : (z 292 = true) ∨ (z 345 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3235 : ¬ (z 236 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c744 : (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c580 : (z 240 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c879 : (z 132 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1277 : (z 254 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1448 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 313 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1517 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1723 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c1644 : (z 261 = true) ∨ (z 317 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 319 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1727 : (z 263 = true) ∨ (z 205 = true) ∨ (z 207 = true) ∨ ¬ (z 149 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1888 : (z 323 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c1944 : (z 267 = true) ∨ (z 323 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 325 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1929 : (z 153 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    : ¬ (z 301 = true) ∨ (z 284 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg5] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg5] using c3233
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit233, unit289, neg5] using c244
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, neg4] using c139
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, neg4] using c234
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit234, unit290, neg5] using c294
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit292, unit345, unit344] using c352
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg1, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, neg1] using c2733
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit228 : (z 228 = true) := by
    simpa [neg1, unit285, unit229] using c2836
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg4, neg5] using c3235
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit181 : (z 181 = true) := by
    simpa [unit237, unit238, neg2] using c486
  have unit182 : (z 182 = true) := by
    simpa [neg3, neg2, unit238] using c537
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg2, unit181] using c532
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit238, unit182] using c481
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg3, neg2] using c584
  have unit242 : (z 242 = true) := by
    simpa [unit241, neg3] using c633
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg5] using c342
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit237, unit293, unit294] using c444
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg3, unit296, unit297] using c594
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit292, unit234, unit236] using c335
  have unit175 : (z 175 = true) := by
    simpa [unit233, neg4, unit231] using c187
  have unit243 : (z 243 = true) := by
    simpa [unit299, unit300, neg0] using c744
  have unit185 : (z 185 = true) := by
    simpa [unit241, unit242, unit243] using c686
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit241, unit183, unit185] using c630
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit185] using c626
  have unit245 : (z 245 = true) := by
    simpa [unit244, neg0, unit243] using c790
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit343, unit244, unit300] using c796
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg3, unit182, unit184] using c580
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit242, unit184] using c682
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, neg0] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c617
  have unit125 : (z 125 = true) := by
    simpa [unit126, unit127] using c567
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit126, unit125, unit182] using c524
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit124, unit125] using c468
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit302, unit188, unit244] using c838
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit188] using c823
  have unit179 : (z 179 = true) := by
    simpa [unit123, unit180, unit181] using c428
  have unit122 : (z 122 = true) := by
    simpa [unit123, unit124] using c417
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c868
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit190 : (z 190 = true) := by
    simpa [unit132, unit189, unit188] using c879
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit123, unit122, unit179] using c374
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit191 : (z 191 = true) := by
    simpa [unit133, unit190, unit189] using c929
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit121, unit122] using c318
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit249 : (z 249 = true) := by
    simpa [unit305, unit247, unit191] using c985
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg4, unit176] using c181
  have unit119 : (z 119 = true) := by
    simpa [unit177, unit176, unit175] using c229
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, unit176] using c224
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit194 : (z 194 = true) := by
    simpa [unit136, unit193, unit192] using c1079
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, unit173] using c72
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit196, unit140] using c1277
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit115, unit116] using c14
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit313 : (z 313 = true) := by
    simpa [unit345, unit311, unit255] using c1343
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit255, unit197] using c1332
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit254, unit198] using c1335
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg1, unit170, unit228] using c2780
  have unit314 : (z 314 = true) := by
    simpa [unit343, unit312, unit256] using c1393
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit142, unit143, unit200] using c1423
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit344, unit313] using c1448
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit144, unit143] using c1468
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit144] using c1517
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit345, unit258, unit314] using c1496
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit316, unit202, unit258] using c1538
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit145, unit146, unit203] using c1573
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit260, unit146, unit202] using c1580
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c1618
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit338, unit224, unit282] using c2638
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit223 : (z 223 = true) := by
    simpa [unit281, unit225, unit167] using c2627
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit343, unit259, unit315] using c1546
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c1584
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit203] using c1626
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit147] using c1667
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit222 : (z 222 = true) := by
    simpa [unit166, unit223, unit224] using c2578
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit316] using c1591
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c1633
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit204] using c1675
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit148, unit149, unit206] using c1723
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit279, unit223] using c2531
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit261, unit317, unit318] using c1644
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit205, unit261, unit262] using c1686
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit343, unit262, unit318] using c1696
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit150, unit149] using c1768
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit150] using c1817
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit278, unit222] using c2481
  have unit219 : (z 219 = true) := by
    simpa [unit163, unit220, unit221] using c2428
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c1734
  have unit207 : (z 207 = true) := by
    simpa [unit263, unit205, unit149] using c1727
  have unit321 : (z 321 = true) := by
    simpa [unit320, unit319] using c1741
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit218 : (z 218 = true) := by
    simpa [unit162, unit219, unit220] using c2378
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c1783
  have unit208 : (z 208 = true) := by
    simpa [unit150, unit207, unit206] using c1779
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit264, unit320, unit321] using c1794
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit343, unit265, unit321] using c1846
  have unit266 : (z 266 = true) := by
    simpa [unit322, unit264, unit208] using c1835
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit265, unit207] using c1832
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : (z 330 = true) := by
    simpa [unit343, unit332, unit274] using c2293
  have unit324 : (z 324 = true) := by
    simpa [unit323, unit322] using c1891
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit266, unit208] using c1882
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit323, unit209, unit265] using c1888
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit151, unit152, unit209] using c1873
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit267, unit323, unit324] using c1944
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c1934
  have unit211 : (z 211 = true) := by
    simpa [unit153, unit210, unit209] using c1929
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit153, unit152] using c1918
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit325, unit324] using c1992
  have unit212 : (z 212 = true) := by
    simpa [unit154, unit211, unit210] using c1979
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  simpa [unit326, unit268, unit270, unit212] using c2035

theorem derive57_3237 (z : ℕ → Bool)
    (c378 : (z 122 = true) ∨ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 180 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c579 : (z 126 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    : ¬ (z 179 = true) ∨ (z 185 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 178 = true) ∨ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit122 : (z 122 = true) := by
    simpa [neg6, neg0, neg3] using c378
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg7, neg0, neg5] using c430
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, neg4] using c523
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit184 : (z 184 = true) := by
    simpa [unit126, neg2, neg4] using c579
  simpa [unit127, neg1, unit184, neg2] using c629

theorem derive57_3238 (z : ℕ → Bool)
    (c3233 : ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3235 : ¬ (z 236 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c352 : (z 292 = true) ∨ (z 345 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c3236 : ¬ (z 301 = true) ∨ (z 284 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c3237 : ¬ (z 179 = true) ∨ (z 185 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 178 = true) ∨ (z 237 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c580 : (z 240 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c2681 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c2074 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 155 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1924 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 152 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1828 : (z 151 = true) ∨ (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 209 = true))
    (c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    : (z 284 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg4] using c3233
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, neg3] using c234
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg3, neg4] using c3235
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit181 : (z 181 = true) := by
    simpa [unit237, unit238, neg1] using c486
  have unit182 : (z 182 = true) := by
    simpa [neg2, neg1, unit238] using c537
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg1, unit181] using c532
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit238, unit182] using c481
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg2, neg1] using c584
  have unit242 : (z 242 = true) := by
    simpa [unit241, neg2] using c633
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg4] using c3228
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit233, unit289, neg4] using c244
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit234, unit290, neg4] using c294
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg4] using c342
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, neg3] using c139
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit292, unit345, unit344] using c352
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit237, unit293, unit294] using c444
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg2, unit296, unit297] using c594
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit292, unit234, unit236] using c335
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit343, unit229, unit287] using c42
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit175 : (z 175 = true) := by
    simpa [unit233, neg3, unit231] using c187
  have unit228 : (z 228 = true) := by
    simpa [neg0, unit285, unit229] using c2836
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg0, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, neg0] using c2733
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3236
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit345, unit299, unit301] using c743
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit299, unit241, unit243] using c685
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit185, unit183, unit180, unit182, unit181, unit178, unit237] using c3237
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit123 : (z 123 = true) := by
    simpa [unit179, unit180, unit181] using c428
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit177] using c226
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, unit176] using c279
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit233, unit175, unit177] using c230
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg3, unit176] using c181
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit119, unit120] using c218
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit177] using c273
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit180] using c423
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit226 : (z 226 = true) := by
    simpa [unit170, unit227, unit228] using c2778
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg2, unit126, unit182] using c580
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit225 : (z 225 = true) := by
    simpa [unit169, unit226, unit227] using c2728
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit282, unit226] using c2681
  have unit281 : (z 281 = true) := by
    simpa [unit339, unit283, unit225] using c2685
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit186] using c723
  have unit187 : (z 187 = true) := by
    simpa [unit243, unit185, unit129] using c727
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit338, unit224, unit282] using c2638
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit188 : (z 188 = true) := by
    simpa [unit130, unit187, unit186] using c779
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit222 : (z 222 = true) := by
    simpa [unit166, unit223, unit224] using c2578
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit246 : (z 246 = true) := by
    simpa [unit302, unit244, unit188] using c835
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit189] using c873
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit304 : (z 304 = true) := by
    simpa [unit345, unit302, unit246] using c893
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, unit279, unit278] using c2487
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit343, unit247, unit303] using c946
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : (z 330 = true) := by
    simpa [unit343, unit332, unit274] using c2293
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit194, unit138] using c1177
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit216] using c2224
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit197 : (z 197 = true) := by
    simpa [unit139, unit196, unit195] using c1229
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c2168
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit158] using c2117
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit312, unit198, unit254] using c1338
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit255, unit197] using c1332
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit213] using c2074
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c2018
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit155] using c1967
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit201 : (z 201 = true) := by
    simpa [unit143, unit200, unit199] using c1429
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit154, unit153, unit210] using c1924
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit211, unit153] using c1927
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit317 : (z 317 = true) := by
    simpa [unit343, unit315, unit259] using c1543
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c1868
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit266, unit210] using c1881
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit207 : (z 207 = true) := by
    simpa [unit151, unit208, unit209] using c1828
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c1817
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit322, unit208, unit266] using c1838
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c1726
  simpa [unit264, unit150, unit206, unit208] using c1780

theorem derive57_3239 (z : ℕ → Bool)
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit173 : (z 173 = true) := by
    simpa [neg0, neg5, neg4] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg3, neg0] using c79
  simpa [neg1, unit172, neg2, unit173] using c27

theorem derive57_3240 (z : ℕ → Bool)
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg0, neg2] using c226
  simpa [unit177, neg0, neg1] using c275
