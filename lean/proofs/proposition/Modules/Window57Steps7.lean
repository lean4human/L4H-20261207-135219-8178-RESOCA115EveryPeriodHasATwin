import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3519 (z : ℕ → Bool)
    (c3363 : ¬ (z 214 = true) ∨ (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2172 : (z 215 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2215 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 103 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2321 : (z 104 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2365 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 106 = true))
    (c2519 : (z 222 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    : ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true) ∨ ¬ (z 217 = true) ∨ (z 163 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 222 = true) ∨ (z 166 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg6, neg5, neg0, neg1, neg2] using c3363
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg2] using c2125
  have unit216 : (z 216 = true) := by
    simpa [neg2, unit214] using c2175
  have unit156 : (z 156 = true) := by
    simpa [unit214, unit213, neg0] using c2079
  have unit160 : (z 160 = true) := by
    simpa [neg6, neg3, unit216] using c2279
  have unit159 : (z 159 = true) := by
    simpa [neg2, unit216, neg3] using c2228
  have unit161 : (z 161 = true) := by
    simpa [unit160, neg3, unit159] using c2274
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c2118
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit214, unit156, unit158] using c2122
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg2, unit157, unit159] using c2172
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit100] using c2159
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit101, unit102, unit159] using c2215
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit102] using c2260
  have unit162 : (z 162 = true) := by
    simpa [unit104, unit161, unit160] using c2321
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c2309
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg4, unit162] using c2418
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit162] using c2365
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg7, unit164, neg8] using c2519
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c2410
  simpa [unit107, unit106, unit108] using c2459

theorem derive57_3522 (z : ℕ → Bool)
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    : ¬ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit263 : (z 263 = true) := by
    simpa [neg2, neg0, neg3] using c1744
  have unit264 : (z 264 = true) := by
    simpa [neg4, neg3, neg0] using c1795
  have unit265 : (z 265 = true) := by
    simpa [unit264, neg3, unit263] using c1790
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg4, unit264, neg5] using c1838
  have unit209 : (z 209 = true) := by
    simpa [neg6, neg5, unit265] using c1887
  simpa [unit208, unit209, neg5, neg1] using c1881

theorem derive57_3523 (z : ℕ → Bool)
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c3344 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 319 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c3522 : ¬ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 213 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 322 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit269 : (z 269 = true) := by
    simpa [neg7, neg8] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, neg7, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg6, neg5] using c1945
  have unit321 : (z 321 = true) := by
    simpa [neg3, unit323] using c1841
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg4, neg0] using c2026
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg4, neg5, neg6, unit269, neg7, neg0] using c3344
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg4] using c1975
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit210, unit319, unit321, neg3, unit266, unit267] using c3522
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit320] using c1691
  have unit260 : (z 260 = true) := by
    simpa [neg1, neg2, unit318] using c1594
  have unit261 : (z 261 = true) := by
    simpa [unit319, unit318, neg2] using c1645
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg4, neg5, neg6, neg7, neg8, unit320, unit261, neg9, unit319, neg10] using c3353
  simpa [unit262, unit261, unit318, unit260] using c1640

theorem derive57_3524 (z : ℕ → Bool)
    (c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 318 = true) ∨ (z 319 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit260 : (z 260 = true) := by
    simpa [neg2, neg3, neg0] using c1594
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg1, neg0] using c1692
  have unit261 : (z 261 = true) := by
    simpa [neg1, neg0, neg3] using c1645
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg4, neg5, neg6, neg7, neg8, unit320, unit261, neg9, neg1, neg10] using c3353
  simpa [unit262, unit261, neg0, unit260] using c1640

theorem derive57_3525 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c3115 : ¬ (z 257 = true) ∨ ¬ (z 255 = true) ∨ (z 254 = true) ∨ (z 195 = true) ∨ ¬ (z 249 = true) ∨ (z 313 = true) ∨ (z 251 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 189 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c3114 : (z 317 = true) ∨ ¬ (z 255 = true) ∨ (z 195 = true) ∨ (z 254 = true) ∨ ¬ (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ ¬ (z 343 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c3523 : ¬ (z 213 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 322 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c3343 : (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 319 = true))
    (c3524 : ¬ (z 318 = true) ∨ (z 319 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c3522 : ¬ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    : (z 253 = true) ∨ (z 322 = true) ∨ (z 212 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 313 = true) ∨ (z 310 = true) ∨ (z 309 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit272 : (z 272 = true) := by
    simpa [neg8, neg9] using c2233
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg3, unit272] using c2134
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, neg7, neg6] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, neg6] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit269 : (z 269 = true) := by
    simpa [unit270, neg3] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg2, unit270, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit321 : (z 321 = true) := by
    simpa [neg1, unit323] using c1841
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit311 : (z 311 = true) := by
    simpa [neg12, neg13] using c1241
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg13, neg14, neg0] using c1185
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg0, neg14] using c3288
  have unit255 : (z 255 = true) := by
    simpa [unit254, neg0] using c1283
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit255, unit254, unit195, neg15, neg11, neg14, neg17, neg18, neg19, neg16] using c3115
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, neg12, unit311] using c1294
  have unit314 : (z 314 = true) := by
    simpa [neg11, unit312] using c1391
  have unit317 : (z 317 = true) := by
    simpa [unit255, unit195, unit254, unit314, neg11, neg15, neg14, neg16, neg17, neg19, neg18, unit343] using c3114
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, neg11, unit314] using c1444
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit316, unit317, neg1, neg2, unit324, unit325, unit270, neg3, neg4, neg20] using c3523
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg4] using c2125
  have unit211 : (z 211 = true) := by
    simpa [neg2, unit213] using c2025
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg4, unit214] using c2176
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit216, neg6, neg7, neg8, neg9, neg5, neg10] using c3343
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit316, unit317, neg2, unit324, unit325, unit270, neg3, neg4, neg20] using c3524
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit318] using c1691
  have unit263 : (z 263 = true) := by
    simpa [unit319, unit320, unit321] using c1744
  have unit264 : (z 264 = true) := by
    simpa [neg1, unit321, unit320] using c1795
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit320, unit319, unit321, neg1, unit266, unit267] using c3522
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit321, unit263] using c1790
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  simpa [unit209, unit267, unit266, unit265] using c1887

theorem derive57_3526 (z : ℕ → Bool)
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c3522 : ¬ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit263 : (z 263 = true) := by
    simpa [neg1, neg0, neg2] using c1744
  have unit264 : (z 264 = true) := by
    simpa [neg3, neg2, neg0] using c1795
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3522
  have unit265 : (z 265 = true) := by
    simpa [unit264, neg2, unit263] using c1790
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg6] using c1975
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  simpa [unit209, neg5, neg4, unit265] using c1887

theorem derive57_3527 (z : ℕ → Bool)
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c2955 : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c3524 : ¬ (z 318 = true) ∨ (z 319 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    : (z 195 = true) ∨ ¬ (z 318 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, neg13, neg3] using c1186
  have unit250 : (z 250 = true) := by
    simpa [neg13, unit252] using c1133
  have unit192 : (z 192 = true) := by
    simpa [neg16, neg14, unit250] using c1036
  have unit193 : (z 193 = true) := by
    simpa [neg13, unit250, neg14] using c1087
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, unit194] using c1176
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, neg3] using c1236
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, neg3] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, neg12, neg11] using c1294
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit314 : (z 314 = true) := by
    simpa [neg10, unit312] using c1391
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, unit256, unit254, neg13, unit196, neg10, neg15, neg14, neg16, neg17, neg18] using c2955
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, neg10, unit314] using c1444
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  simpa [neg1, neg2, unit316, unit317, neg4, neg5, neg6, neg7, neg8, neg9, neg19] using c3524

theorem derive57_3528 (z : ℕ → Bool)
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 263 = true) ∨ (z 320 = true) ∨ (z 319 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg4, neg5, neg6, neg7, neg8, neg2, neg0, neg9, neg3, neg10] using c3353
  simpa [unit262, neg0, neg1] using c1684

theorem derive57_3529 (z : ℕ → Bool)
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    : ¬ (z 260 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true) ∨ (z 316 = true) ∨ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit203 : (z 203 = true) := by
    simpa [neg6, neg0, neg2] using c1587
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg5, neg4, neg0] using c1538
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c1526
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c1475
  simpa [unit201, unit200, neg3, neg1] using c1432

theorem derive57_3530 (z : ℕ → Bool)
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c3378 : ¬ (z 206 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 264 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    : ¬ (z 262 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 154 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit206 : (z 206 = true) := by
    simpa [neg6, neg2, neg0] using c1737
  have unit205 : (z 205 = true) := by
    simpa [neg1, neg0, neg2] using c1686
  have unit207 : (z 207 = true) := by
    simpa [unit206, neg2, unit205] using c1732
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg6, unit206, neg3] using c1780
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit206, neg3, neg4, neg6] using c3378
  have unit151 : (z 151 = true) := by
    simpa [neg4, neg3, unit207] using c1829
  have unit152 : (z 152 = true) := by
    simpa [unit153, neg5] using c1917
  simpa [unit150, unit151, neg3, unit152] using c1823

theorem derive57_3531 (z : ℕ → Bool)
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c3529 : ¬ (z 260 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true) ∨ (z 316 = true) ∨ (z 261 = true))
    : (z 255 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 315 = true) ∨ (z 316 = true) ∨ (z 261 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg0, neg7, neg5] using c1290
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg0, neg6, neg7] using c1345
  have unit256 : (z 256 = true) := by
    simpa [neg0, unit254] using c1333
  have unit314 : (z 314 = true) := by
    simpa [neg6, unit312] using c1391
  have unit258 : (z 258 = true) := by
    simpa [neg3, neg2, unit314] using c1495
  have unit257 : (z 257 = true) := by
    simpa [neg6, unit314, neg2] using c1444
  have unit259 : (z 259 = true) := by
    simpa [unit258, neg2, unit257] using c1490
  have unit199 : (z 199 = true) := by
    simpa [neg0, unit256, unit257] using c1386
  simpa [neg1, unit199, unit259, unit257, unit258, neg3, neg4] using c3529

theorem derive57_3532 (z : ℕ → Bool)
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 204 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg7, neg4, neg0] using c1388
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg2, neg0] using c1484
  have unit200 : (z 200 = true) := by
    simpa [neg2, neg0, neg3] using c1437
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg5, unit259, neg6] using c1585
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, neg0] using c1431
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, neg1] using c1576
  simpa [unit202, unit201, unit203] using c1525

theorem derive57_3533 (z : ℕ → Bool)
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1778 : (z 150 = true) ∨ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 208 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c3532 : ¬ (z 257 = true) ∨ ¬ (z 204 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    : ¬ (z 207 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 206 = true) ∨ ¬ (z 260 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit151 : (z 151 = true) := by
    simpa [neg9, neg8, neg0] using c1829
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg4, neg0] using c1726
  have unit150 : (z 150 = true) := by
    simpa [neg4, neg0, neg8] using c1778
  have unit204 : (z 204 = true) := by
    simpa [unit205, neg4] using c1675
  have unit149 : (z 149 = true) := by
    simpa [unit150, neg0, unit151] using c1773
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit204, neg1, neg2, neg3, neg6, neg7, neg10] using c3532
  have unit199 : (z 199 = true) := by
    simpa [unit257, neg2, neg3] using c1387
  have unit259 : (z 259 = true) := by
    simpa [neg1, unit257] using c1483
  have unit203 : (z 203 = true) := by
    simpa [neg7, neg5, unit259] using c1587
  have unit202 : (z 202 = true) := by
    simpa [neg1, unit259, neg5] using c1536
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit259, unit203] using c1531
  have unit147 : (z 147 = true) := by
    simpa [unit205, unit204, unit203] using c1629
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit257, unit199, unit201] using c1430
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit149] using c1668
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg1, unit200, unit202] using c1480
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit204, unit148] using c1623
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  simpa [unit144, unit145, unit202, unit146] using c1523

theorem derive57_3534 (z : ℕ → Bool)
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c1673 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 149 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 206 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit203 : (z 203 = true) := by
    simpa [neg6, neg5, neg0] using c1587
  have unit202 : (z 202 = true) := by
    simpa [neg3, neg0, neg5] using c1536
  have unit204 : (z 204 = true) := by
    simpa [unit203, neg5, unit202] using c1582
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg6, unit203, neg2] using c1630
  have unit148 : (z 148 = true) := by
    simpa [neg4, neg2, unit204] using c1679
  simpa [unit147, unit148, neg2, neg1] using c1673

theorem derive57_3535 (z : ℕ → Bool)
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c3532 : ¬ (z 257 = true) ∨ ¬ (z 204 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    : (z 259 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit257 : (z 257 = true) := by
    simpa [neg1, neg0] using c1483
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg4, neg0, neg5] using c1585
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg6, neg3, unit257] using c1388
  have unit200 : (z 200 = true) := by
    simpa [neg1, unit257, neg2] using c1437
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit257, neg1, neg2, neg3, neg4, neg5, neg6] using c3532
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c1575
  simpa [unit201, unit200, unit202] using c1476

theorem derive57_3536 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c3528 : ¬ (z 261 = true) ∨ ¬ (z 263 = true) ∨ (z 320 = true) ∨ (z 319 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c3530 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 154 = true) ∨ (z 264 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c3531 : (z 255 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 315 = true) ∨ (z 316 = true) ∨ (z 261 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c3533 : ¬ (z 207 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 206 = true) ∨ ¬ (z 260 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 313 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1827 : (z 265 = true) ∨ (z 207 = true) ∨ (z 209 = true) ∨ ¬ (z 151 = true))
    (c3535 : (z 259 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c3534 : ¬ (z 259 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 206 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    : (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit290 : (z 290 = true) := by
    simpa [neg12, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit269 : (z 269 = true) := by
    simpa [neg6, neg7] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg3, neg6, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg4] using c1896
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg12, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg5, neg4] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg1, unit321, unit322, unit266, unit267, neg3] using c3526
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit345, unit320, unit322] using c1793
  have unit318 : (z 318 = true) := by
    simpa [neg1, unit320] using c1691
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit268, neg0, neg3] using c1977
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg3] using c1975
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, unit211] using c1926
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit209, unit267, unit266] using c1887
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg0] using c1875
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit263, unit320, neg1, neg3, neg4, neg5, neg6, neg7, neg8, unit345] using c3528
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg1, unit318] using c1645
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit263, unit208, unit209, unit154, unit264] using c3530
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c1633
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit320, unit262, unit264] using c1735
  have unit255 : (z 255 = true) := by
    simpa [unit260, unit315, unit316, unit261, neg2, neg9, neg10] using c3531
  have unit254 : (z 254 = true) := by
    simpa [neg2, unit255] using c1284
  have unit312 : (z 312 = true) := by
    simpa [unit344, neg11, unit254] using c1293
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg9, unit312] using c1392
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg2] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit345, unit314, unit316] using c1493
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit258, unit256, unit255, unit206, unit260, unit317, unit261, unit208, unit209, neg9] using c3533
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit207] using c1725
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit265, unit207, unit209] using c1827
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit256, unit255, unit317, unit261, neg9] using c3535
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit260, unit259] using c1587
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit259, unit205, unit258, unit206, unit260, unit261] using c3534
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit261, unit203, unit205] using c1630
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit151] using c1767
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit149] using c1667
  simpa [unit149, unit148, unit150] using c1718

theorem derive57_3537 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3531 : (z 255 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 315 = true) ∨ (z 316 = true) ∨ (z 261 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c3535 : (z 259 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c3532 : ¬ (z 257 = true) ∨ ¬ (z 204 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    : ¬ (z 260 = true) ∨ ¬ (z 207 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit315 : (z 315 = true) := by
    simpa [neg2, neg3] using c1541
  have unit290 : (z 290 = true) := by
    simpa [neg11, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg11, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg4, neg0] using c1634
  have unit255 : (z 255 = true) := by
    simpa [neg0, unit315, neg2, neg4, neg7, neg8, neg9] using c3531
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg6, unit262, neg5] using c1735
  have unit254 : (z 254 = true) := by
    simpa [neg7, unit255] using c1284
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, neg1] using c1726
  have unit312 : (z 312 = true) := by
    simpa [unit344, neg10, unit254] using c1293
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg8, unit312] using c1392
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg7] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit345, unit314, neg2] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit256, unit255, neg3, neg4, neg8] using c3535
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit204, unit258, unit256, unit255, neg3, neg4, neg8] using c3532
  have unit203 : (z 203 = true) := by
    simpa [neg4, neg0, unit259] using c1587
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit259, neg0] using c1536
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit259, unit203] using c1531
  have unit147 : (z 147 = true) := by
    simpa [unit205, unit204, unit203] using c1629
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit257, unit199, unit201] using c1430
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit258, unit200, unit202] using c1480
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit202] using c1523
  simpa [unit146, unit145, unit147] using c1568

theorem derive57_3538 (z : ℕ → Bool)
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1578 : (z 146 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c1723 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true))
    : ¬ (z 203 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg6, neg0, neg4] using c1630
  have unit146 : (z 146 = true) := by
    simpa [neg1, neg0, neg3] using c1578
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c1618
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit147] using c1667
  simpa [unit148, unit149, neg5, neg2] using c1723

theorem derive57_3539 (z : ℕ → Bool)
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c3532 : ¬ (z 257 = true) ∨ ¬ (z 204 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c3538 : ¬ (z 203 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 261 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    : (z 314 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 260 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit262 : (z 262 = true) := by
    simpa [neg7, neg4] using c1633
  have unit204 : (z 204 = true) := by
    simpa [neg2, unit262, neg3] using c1681
  have unit312 : (z 312 = true) := by
    simpa [neg10, neg0] using c1391
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg16, neg0, neg5] using c1493
  have unit254 : (z 254 = true) := by
    simpa [neg12, neg11, unit312] using c1294
  have unit255 : (z 255 = true) := by
    simpa [neg10, unit312, neg11] using c1345
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg9] using c3274
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit204, unit258, unit256, unit255, neg6, neg7, neg10] using c3532
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg5, unit258, neg4] using c1535
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, neg1, unit204, neg2, neg3, neg7] using c3538
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c1525
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit257, unit199, unit201] using c1430
  have unit144 : (z 144 = true) := by
    simpa [unit202, unit201, unit200] using c1479
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit256, unit200] using c1381
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c1418
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit255, unit199] using c1331
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1367
  have unit196 : (z 196 = true) := by
    simpa [neg8, unit197] using c1226
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit198] using c1324
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg12, unit196, unit254] using c1238
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1268
  have unit250 : (z 250 = true) := by
    simpa [neg13, unit252] using c1133
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1217
  have unit192 : (z 192 = true) := by
    simpa [neg15, neg14, unit250] using c1036
  have unit193 : (z 193 = true) := by
    simpa [neg13, unit250, neg14] using c1087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit252, unit138, unit196] using c1180
  simpa [unit194, unit193, unit250, unit192] using c1082

theorem derive57_3540 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3536 : (z 210 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c3528 : ¬ (z 261 = true) ∨ ¬ (z 263 = true) ∨ (z 320 = true) ∨ (z 319 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3537 : ¬ (z 260 = true) ∨ ¬ (z 207 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 289 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c3539 : (z 314 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 260 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c3368 : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c1774 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 149 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit210 : (z 210 = true) := by
    simpa [neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg16] using c3536
  have unit290 : (z 290 = true) := by
    simpa [neg16, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit269 : (z 269 = true) := by
    simpa [neg7, neg8] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, neg7, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg5] using c1896
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg16, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg6, neg5] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg2, unit321, unit322, unit266, unit267, neg4] using c3526
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit345, unit320, unit322] using c1793
  have unit318 : (z 318 = true) := by
    simpa [neg2, unit320] using c1691
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg0] using c1784
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit320, neg2, neg4, neg5, neg6, neg7, neg8, neg9, unit345] using c3528
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, unit265, unit267] using c1885
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg2, unit318] using c1645
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit207, unit316, unit317, unit261, unit264, unit320, neg3, neg10, neg11, neg12, neg16] using c3537
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c1633
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  have unit206 : (z 206 = true) := by
    simpa [unit264, neg0, unit262] using c1737
  have unit205 : (z 205 = true) := by
    simpa [unit261, unit262, neg0] using c1686
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit262, unit206] using c1681
  have unit150 : (z 150 = true) := by
    simpa [unit208, unit207, unit206] using c1779
  have unit314 : (z 314 = true) := by
    simpa [unit150, unit205, unit206, unit260, unit316, unit317, unit261, neg1, neg3, neg10, neg11, neg12, neg13, neg14, neg15, unit345] using c3539
  have unit258 : (z 258 = true) := by
    simpa [unit316, unit315, unit314] using c1495
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit262, unit208, unit265, unit264, unit318, unit323, unit267, unit314, neg2] using c3368
  have unit202 : (z 202 = true) := by
    simpa [unit260, unit259, unit258] using c1537
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit207] using c1774
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit204] using c1576
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c1718
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit261, unit203, unit205] using c1630
  simpa [unit148, unit147, unit149] using c1667

theorem derive57_3541 (z : ℕ → Bool)
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1728 : (z 149 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    : ¬ (z 206 = true) ∨ (z 202 = true) ∨ ¬ (z 207 = true) ∨ (z 205 = true) ∨ ¬ (z 208 = true) ∨ (z 260 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, neg0] using c1676
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg6, neg0, neg4] using c1780
  have unit149 : (z 149 = true) := by
    simpa [neg3, neg0, neg2] using c1728
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg5, neg1, unit204] using c1577
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, neg0] using c1724
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c1668
  simpa [unit147, unit146, unit148] using c1617

theorem derive57_3542 (z : ℕ → Bool)
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    : (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 199 = true) ∨ (z 257 = true) ∨ (z 202 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg0, neg5, neg1] using c1629
  have unit201 : (z 201 = true) := by
    simpa [neg4, unit203] using c1525
  have unit200 : (z 200 = true) := by
    simpa [neg2, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [neg3, neg2, unit201] using c1430
  have unit144 : (z 144 = true) := by
    simpa [neg4, unit201, unit200] using c1479
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit201] using c1473
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c1518
  simpa [unit146, unit145, neg0] using c1567

theorem derive57_3543 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c3527 : (z 195 = true) ∨ ¬ (z 318 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true))
    (c3540 : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 289 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3376 : ¬ (z 265 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1685 : (z 319 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c3541 : ¬ (z 206 = true) ∨ (z 202 = true) ∨ ¬ (z 207 = true) ∨ (z 205 = true) ∨ ¬ (z 208 = true) ∨ (z 260 = true) ∨ (z 264 = true))
    (c1778 : (z 150 = true) ∨ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 208 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c3542 : (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 199 = true) ∨ (z 257 = true) ∨ (z 202 = true) ∨ (z 205 = true))
    (c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1578 : (z 146 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1472 : (z 201 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1722 : (z 206 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1522 : (z 202 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c1672 : (z 205 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    : (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit290 : (z 290 = true) := by
    simpa [neg17, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit269 : (z 269 = true) := by
    simpa [neg5, neg6] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg2, neg5, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg3] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg4, neg3] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg17, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg0, unit321, unit322, unit266, unit267, neg2] using c3526
  have unit318 : (z 318 = true) := by
    simpa [neg0, unit320] using c1691
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit345, unit320, unit322] using c1793
  have unit195 : (z 195 = true) := by
    simpa [unit318, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, unit345] using c3527
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit195, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg14, neg17] using c3540
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c1733
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c1783
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg2, neg3, neg4, neg5, neg6, unit262, unit320, neg7, neg0, unit345] using c3353
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c1634
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit265, unit266, neg2, unit264, unit320, neg3, neg4, neg5, neg6, neg7, neg0, unit345] using c3376
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit266, unit265] using c1887
  have unit208 : (z 208 = true) := by
    simpa [unit264, unit265, unit266] using c1836
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg0, unit318] using c1645
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg0, unit261, unit263] using c1685
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  have unit312 : (z 312 = true) := by
    simpa [neg8, unit314] using c1391
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit255 : (z 255 = true) := by
    simpa [neg8, unit312, neg9] using c1345
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg1] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit345, unit314, unit316] using c1493
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit316, unit258, unit260] using c1535
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit258, unit259] using c1484
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit202, unit207, unit205, unit208, unit260, unit264] using c3541
  have unit150 : (z 150 = true) := by
    simpa [unit206, unit207, unit208] using c1778
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit147 : (z 147 = true) := by
    simpa [unit204, unit199, unit257, unit202, unit205] using c3542
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit205, unit147] using c1627
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c1526
  have unit146 : (z 146 = true) := by
    simpa [unit202, unit203, unit204] using c1578
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c1475
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit203, unit147] using c1573
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit143 : (z 143 = true) := by
    simpa [unit201, unit200, unit199] using c1429
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit145] using c1468
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit201, unit143, unit145] using c1472
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit206, unit148, unit150] using c1722
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit150] using c1718
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit202, unit144, unit146] using c1522
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit205, unit147, unit149] using c1672
  have unit89 : (z 89 = true) := by
    simpa [unit88, unit87] using c1509
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1659
  simpa [unit88, unit89, unit146, unit90] using c1565

theorem derive57_3544 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2940 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2969 : ¬ (z 251 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c2945 : ¬ (z 313 = true) ∨ (z 244 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c3421 : (z 63 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 62 = true) ∨ (z 124 = true) ∨ (z 121 = true) ∨ (z 179 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2765 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 114 = true))
    (c2715 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 113 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2665 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 112 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c3514 : ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 165 = true) ∨ (z 166 = true) ∨ ¬ (z 110 = true) ∨ (z 280 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c3348 : (z 219 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 277 = true) ∨ ¬ (z 220 = true) ∨ (z 221 = true))
    (c3118 : ¬ (z 223 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3519 : ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true) ∨ ¬ (z 217 = true) ∨ (z 163 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 222 = true) ∨ (z 166 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c3525 : (z 253 = true) ∨ (z 322 = true) ∨ (z 212 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 313 = true) ∨ (z 310 = true) ∨ (z 309 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true))
    (c3543 : (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 289 = true))
    (c3344 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 319 = true))
    (c3343 : (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 319 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    : ¬ (z 122 = true) ∨ (z 244 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit305 : (z 305 = true) := by
    simpa [neg5, neg6] using c941
  have unit246 : (z 246 = true) := by
    simpa [neg7, neg1] using c833
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit246, neg2, neg5, neg7] using c2942
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, neg5, unit305] using c994
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit246, neg2, neg3, neg4, neg7, neg8, neg9, neg11, neg10] using c2940
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg6, neg7, unit247] using c885
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit189, unit249, unit307, unit248] using c2969
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit281 : (z 281 = true) := by
    simpa [neg16, neg17] using c2683
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg15, unit281, neg16, neg18] using c3324
  have unit172 : (z 172 = true) := by
    simpa [neg22, neg21] using c22
  have unit290 : (z 290 = true) := by
    simpa [neg25, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg25, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg10, neg0] using c318
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg11, neg0, neg10] using c2945
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg10] using c267
  have unit117 : (z 117 = true) := by
    simpa [neg20, neg23, unit119] using c173
  have unit62 : (z 62 = true) := by
    simpa [unit120, unit119, neg20] using c221
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg24, neg20] using c123
  have unit63 : (z 63 = true) := by
    simpa [neg0, unit62, neg4, neg10, neg11] using c3421
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg21, unit117] using c71
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit119, unit63] using c215
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg22, unit115] using c2823
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg20, unit62] using c165
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg19, unit171] using c2773
  have unit168 : (z 168 = true) := by
    simpa [unit169, neg18, unit170] using c2723
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit117, unit61] using c115
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg17, unit169, neg19] using c2730
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg16, unit168, neg18] using c2680
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit116, unit60] using c63
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, neg16, unit281] using c2637
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit115, unit59] using c11
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit171, unit58] using c2815
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit170, unit114] using c2765
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit169, unit113] using c2715
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit225, unit111, unit169] using c2672
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit168, unit112] using c2665
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, unit224, unit223] using c2579
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, unit279, unit278] using c2487
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg13, unit220, unit278] using c2438
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg13, neg12] using c2395
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit222, unit223, unit225, unit280] using c3366
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, neg12] using c2342
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit221, unit222, unit165, unit166, unit110, unit280, unit223, unit225] using c3514
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit163, unit221, unit220] using c2429
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit219, unit275, unit331, unit277, unit220, unit221] using c3348
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit223, unit220, unit219, unit272, unit327, unit281, neg14, neg15, neg16, unit345, unit344] using c3118
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit215, unit217, unit163, unit274, unit218, unit222, unit166] using c3519
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, unit324] using c1896
  have unit253 : (z 253 = true) := by
    simpa [unit322, unit212, unit271, unit215, unit217, unit327, unit328, unit273, unit274, unit218, unit313, unit310, unit309, unit251, unit249, unit189, unit248, neg2, neg7, unit345] using c3525
  have unit319 : (z 319 = true) := by
    simpa [unit253, unit212, unit324, unit325, unit270, unit271, unit215, unit313, unit311, unit310, unit251, unit249, unit189, unit248, neg2, neg7, neg25] using c3543
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit324, unit325, unit269, unit270, unit319] using c3344
  have unit216 : (z 216 = true) := by
    simpa [unit327, unit328, unit273, unit274, unit217, unit218, unit319] using c3343
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit215] using c2125
  simpa [unit215, unit214, unit216] using c2176

theorem derive57_3545 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c3509 : ¬ (z 179 = true) ∨ ¬ (z 299 = true) ∨ (z 298 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 178 = true) ∨ (z 294 = true) ∨ (z 236 = true) ∨ (z 177 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c2913 : ¬ (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c3510 : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c3512 : ¬ (z 182 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 300 = true) ∨ (z 242 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ ¬ (z 174 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c2923 : ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 242 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c3544 : ¬ (z 122 = true) ∨ (z 244 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 289 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    : ¬ (z 181 = true) ∨ (z 335 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ (z 176 = true) ∨ ¬ (z 237 = true) ∨ (z 236 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 174 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit334 : ¬ (z 334 = true) := by
    simpa [neg1, neg2] using c2492
  have unit333 : (z 333 = true) := by
    simpa [unit334, neg1] using c2441
  have unit281 : (z 281 = true) := by
    simpa [neg4, neg5] using c2683
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg3, unit281, neg4, neg6] using c3324
  have unit172 : (z 172 = true) := by
    simpa [neg9, neg8] using c22
  have unit175 : (z 175 = true) := by
    simpa [neg10, neg14] using c225
  have unit118 : (z 118 = true) := by
    simpa [neg10, unit175, neg15] using c179
  have unit178 : (z 178 = true) := by
    simpa [neg14, neg10] using c275
  have unit290 : (z 290 = true) := by
    simpa [neg16, unit291] using c241
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg12, unit292, unit293] using c394
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg16, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, neg11, unit293] using c446
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, neg0, neg11] using c488
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit299, unit298, unit239, neg0, unit334, neg1, unit279, neg4, neg5, neg6, neg7, unit172, unit118, unit175, unit178, unit294, neg12, neg14, unit345, unit344] using c3509
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg13, neg14, unit179] using c327
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, neg12, neg11] using c436
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit298, unit240, unit239, neg0] using c2913
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit240, unit121, unit180, unit239, neg0] using c3510
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit297, unit239, unit241] using c585
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, unit183, unit301, unit242] using c2915
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit304, unit303, unit245, unit243, unit183, unit300, unit242, unit121, unit180, unit239, neg0, unit333, unit334, unit279, neg4, neg5, neg6, neg7, neg8, neg9, unit175, neg10, neg15, unit345, unit344] using c3512
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit238, unit180, unit182] using c477
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit124, unit183, unit242] using c2923
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit244, unit186, unit184, unit124, unit304, unit303, unit245, unit183, unit241, unit121, unit179, unit333, unit334, neg2, neg3, neg4, neg5, neg6, neg7, unit118, neg8, neg9, unit175, neg15, neg16] using c3544
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c317
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit180, unit122, unit124] using c419
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg10, unit118, unit120] using c222
  have unit63 : (z 63 = true) := by
    simpa [unit121, unit120, unit119] using c271
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit120] using c265
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  simpa [unit65, unit64, unit66] using c359

theorem derive57_3546 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c3507 : ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c3508 : ¬ (z 176 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c3545 : ¬ (z 181 = true) ∨ (z 335 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ (z 176 = true) ∨ ¬ (z 237 = true) ∨ (z 236 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 174 = true) ∨ (z 289 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c3011 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 181 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c3221 : (z 291 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ (z 233 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 182 = true) ∨ (z 236 = true) ∨ (z 181 = true) ∨ ¬ (z 121 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    : (z 233 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0] using c3227
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg1] using c234
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg0] using c183
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit343, unit287] using c43
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit342, unit229] using c2839
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg0, neg1] using c3507
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg0, neg1] using c286
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, neg1] using c334
  have unit237 : (z 237 = true) := by
    simpa [unit235, neg1] using c3216
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, neg1] using c3508
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c275
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c225
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit173] using c22
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit284, unit228] using c2781
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, unit227, unit285] using c2788
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit335, unit336, unit337, unit282, unit283, unit226, unit227, unit173, unit228, unit176, unit237, unit236, unit235, unit177, unit174, unit289] using c3545
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit181] using c3218
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit237, unit179] using c432
  have unit121 : (z 121 = true) := by
    simpa [unit177, unit178, unit179] using c328
  have unit122 : (z 122 = true) := by
    simpa [unit180, unit179, unit178] using c379
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, unit236, unit237] using c436
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit123 : (z 123 = true) := by
    simpa [unit236, unit237, unit238, unit181, unit122, unit292, unit291, neg0] using c3011
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit236] using c3018
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  simpa [unit291, unit240, unit239, neg0, unit123, neg1, unit122, unit182, unit236, unit181, unit121, unit177, unit176] using c3221

theorem derive57_3548 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    : ¬ (z 177 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit291, neg0, neg3] using c288
  simpa [unit235, neg1, neg0, neg2] using c330

theorem derive57_3549 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c3099 : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c3107 : (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    : (z 177 = true) ∨ ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit233 : (z 233 = true) := by
    simpa [neg3] using c3546
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit343] using c150
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit343] using c3099
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg3, unit233] using c287
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg0, unit235, neg1] using c331
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, neg3] using c337
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, neg1, unit236] using c381
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg2, unit237, unit293] using c446
  have unit238 : (z 238 = true) := by
    simpa [unit180, unit237, unit236] using c437
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, neg1] using c426
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit298 : (z 298 = true) := by
    simpa [unit296, neg3, unit289, unit292, unit293, neg2, unit344] using c3107
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit296, unit182, unit238] using c538
  simpa [unit240, unit296, unit297, unit298] using c594

theorem derive57_3550 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c638 : (z 298 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c680 : (z 242 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c2785 : (z 341 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c2731 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 227 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2684 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2630 : (z 281 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c879 : (z 132 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c3402 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ (z 130 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1277 : (z 254 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 140 = true))
    (c2195 : (z 272 = true) ∨ (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 328 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1329 : (z 141 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c2027 : (z 269 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 155 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1517 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1978 : (z 154 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1667 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1723 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    : (z 181 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 237 = true) ∨ (z 236 = true) ∨ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ (z 340 = true) ∨ (z 285 = true) ∨ (z 341 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit339 : (z 339 = true) := by
    simpa [neg12, neg14] using c2741
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg15, unit343] using c150
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, neg7, neg11] using c432
  have unit122 : (z 122 = true) := by
    simpa [unit180, neg11, neg10] using c379
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, neg8, neg7] using c436
  have unit182 : (z 182 = true) := by
    simpa [neg0, unit180] using c475
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg9, unit122] using c318
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg9, unit122, neg11] using c373
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, neg8] using c3018
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg9] using c267
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, neg5, neg4] using c544
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg15, unit240, neg4] using c596
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, neg6] using c224
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit183 : (z 183 = true) := by
    simpa [unit239, neg0, unit125] using c527
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit128 : (z 128 = true) := by
    simpa [unit125, unit124, unit182] using c3003
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit240, unit182] using c582
  have unit241 : (z 241 = true) := by
    simpa [unit297, unit239, unit183] using c585
  have unit185 : (z 185 = true) := by
    simpa [unit127, unit184, unit183] using c629
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, neg3] using c72
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit298, unit184, unit240] using c638
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c684
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit228 : (z 228 = true) := by
    simpa [unit115, neg2, neg3] using c24
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit115, unit116] using c14
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit242, unit128, unit184] using c680
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit242] using c733
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit227 : (z 227 = true) := by
    simpa [unit171, unit228, neg2] using c2828
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit283 : (z 283 = true) := by
    simpa [neg14, neg13, unit227] using c2785
  have unit226 : (z 226 = true) := by
    simpa [unit227, neg1, unit228] using c2781
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, unit243, unit244] using c786
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit189 : (z 189 = true) := by
    simpa [unit245, unit187, unit131] using c827
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit283, unit227] using c2731
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg12, unit226, neg1] using c2738
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit188] using c823
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, neg12, unit339] using c2695
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c2684
  have unit224 : (z 224 = true) := by
    simpa [unit168, unit225, unit226] using c2678
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit281, unit167, unit225] using c2630
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit190 : (z 190 = true) := by
    simpa [unit132, unit189, unit188] using c879
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit130] using c3402
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, unit281, unit280] using c2587
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit248 : (z 248 = true) := by
    simpa [unit304, unit246, unit190] using c935
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit220 : (z 220 = true) := by
    simpa [unit278, unit222, unit164] using c2477
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit279, unit337, unit336] using c2545
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg15, unit249, unit305] using c1046
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit332 : (z 332 = true) := by
    simpa [neg15, unit334, unit276] using c2393
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit276, unit220] using c2381
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit218] using c2324
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit215] using c2174
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit196, unit140] using c1277
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit272, unit330, unit329] using c2195
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit272, unit158, unit216] using c2180
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit199 : (z 199 = true) := by
    simpa [unit141, unit198, unit197] using c1329
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit256, unit198] using c1382
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit214, unit272, unit271] using c2137
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit142, unit143, unit200] using c1423
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit314, unit200, unit256] using c1438
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit144, unit143] using c1468
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit202 : (z 202 = true) := by
    simpa [unit144, unit201, unit200] using c1479
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit212] using c2024
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit211 : (z 211 = true) := by
    simpa [unit269, unit213, unit155] using c2027
  have unit318 : (z 318 = true) := by
    simpa [unit315, unit258, unit314] using c3268
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit144] using c1517
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit210 : (z 210 = true) := by
    simpa [unit154, unit211, unit212] using c1978
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit145, unit146, unit203] using c1573
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c1618
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit324, unit210, unit268] using c1938
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  have unit205 : (z 205 = true) := by
    simpa [unit147, unit204, unit203] using c1629
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit147] using c1667
  have unit319 : (z 319 = true) := by
    simpa [neg15, unit317, unit261] using c1643
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit206 : (z 206 = true) := by
    simpa [unit148, unit205, unit204] using c1679
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit266, unit152, unit210] using c1880
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit148, unit149, unit206] using c1723
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit263, unit205] using c1732
  simpa [unit150, unit208, unit207, unit206] using c1779

theorem derive57_3551 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3445 : (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3099 : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c3549 : (z 177 = true) ∨ ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c3548 : ¬ (z 177 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 233 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c3550 : (z 181 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 296 = true) ∨ (z 295 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 237 = true) ∨ (z 236 = true) ∨ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ (z 340 = true) ∨ (z 285 = true) ∨ (z 341 = true) ∨ (z 345 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c3109 : (z 240 = true) ∨ (z 236 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 230 = true) ∨ (z 287 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 286 = true) ∨ (z 291 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit233 : (z 233 = true) := by
    simpa [neg2] using c3546
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg1, unit343] using c150
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit232 : (z 232 = true) := by
    simpa [neg2, unit289, unit233] using c3445
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg1, unit231, unit289] using c146
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg1, unit341, unit286] using c2843
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit343] using c3099
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit177 : (z 177 = true) := by
    simpa [neg0, neg1, neg2] using c3549
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit291, unit177, unit233] using c288
  have unit178 : (z 178 = true) := by
    simpa [unit177, neg0] using c326
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit177, neg0, unit233] using c3548
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, neg2] using c334
  have unit237 : (z 237 = true) := by
    simpa [unit235, neg2] using c3216
  have unit176 : (z 176 = true) := by
    simpa [unit177, neg2, unit178] using c281
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg1, unit237, unit293] using c446
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit181 : (z 181 = true) := by
    simpa [unit284, unit172, unit173, unit296, unit295, unit176, unit237, unit236, unit121, unit178, neg0, unit340, unit285, unit341, neg1] using c3550
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, unit181, unit237] using c488
  have unit180 : (z 180 = true) := by
    simpa [neg0, unit181] using c426
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit238 : (z 238 = true) := by
    simpa [unit294, unit236, unit180] using c435
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  simpa [unit240, unit236, unit295, unit296, unit298, unit230, unit287, unit231, unit232, neg2, unit233, unit286, unit291, neg1, unit344] using c3109

theorem derive57_3553 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3445 : (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c3099 : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c3110 : (z 237 = true) ∨ ¬ (z 240 = true) ∨ (z 236 = true) ∨ (z 295 = true) ∨ (z 298 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 291 = true) ∨ (z 286 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg1, neg2] using c3551
  have unit233 : (z 233 = true) := by
    simpa [neg2] using c3546
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg1, unit343] using c150
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit232 : (z 232 = true) := by
    simpa [neg2, unit289, unit233] using c3445
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg1, unit231, unit289] using c146
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit343] using c3099
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg2, unit233] using c287
  have unit178 : (z 178 = true) := by
    simpa [neg0, unit179] using c325
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit292, unit178, neg2] using c338
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit181 : (z 181 = true) := by
    simpa [unit179, unit178] using c3218
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit238] using c481
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : (z 239 = true) := by
    simpa [unit295, unit237, unit181] using c485
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, unit238] using c537
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg1, unit240, unit296] using c596
  simpa [unit237, unit240, unit236, unit295, unit298, unit342, unit230, unit231, unit232, neg2, unit233, unit291, unit286, neg1, unit344] using c3110

theorem derive57_3554 (z : ℕ → Bool)
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c3420 : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    : ¬ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 121 = true) ∨ (z 285 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit228 : (z 228 = true) := by
    simpa [neg0, neg2] using c2826
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg6, neg0, neg2] using c2830
  have unit115 : ¬ (z 115 = true) := by
    simpa [neg1, unit228, neg3] using c26
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit171] using c13
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit115, unit170, unit228, neg3] using c3420
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, neg3] using c71
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c167
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, neg4] using c223
  simpa [unit120, unit119, neg5] using c268

theorem derive57_3555 (z : ℕ → Bool)
    (c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    : ¬ (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit115 : ¬ (z 115 = true) := by
    simpa [neg2, neg0, neg4] using c26
  have unit171 : (z 171 = true) := by
    simpa [neg1, neg0, neg3] using c2828
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit171] using c14
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c65
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, neg5] using c123
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c168
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c217
  simpa [unit119, unit120, neg7, neg6] using c273

theorem derive57_3556 (z : ℕ → Bool)
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c569 : (z 183 = true) ∨ (z 125 = true) ∨ (z 127 = true) ∨ ¬ (z 69 = true))
    (c621 : (z 70 = true) ∨ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c869 : (z 189 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 75 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c3305 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true))
    (c3041 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c2669 : (z 225 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1121 : (z 80 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true))
    (c1172 : (z 195 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2470 : (z 107 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c2901 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ (z 109 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3043 : ¬ (z 249 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true))
    (c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c2270 : (z 103 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1319 : (z 198 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 84 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c2955 : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c1371 : (z 85 = true) ∨ (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 141 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1465 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 88 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1510 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1571 : (z 89 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c2077 : (z 270 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c1685 : (z 319 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1782 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1922 : (z 210 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1879 : (z 152 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    : ¬ (z 123 = true) ∨ ¬ (z 168 = true) ∨ (z 225 = true) ∨ ¬ (z 114 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 120 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ (z 183 = true) ∨ (z 124 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ ¬ (z 121 = true) ∨ (z 179 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit223 : (z 223 = true) := by
    simpa [neg6, neg2] using c2625
  have unit278 : (z 278 = true) := by
    simpa [neg22, neg5] using c2533
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg11, neg12] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg11] using c1091
  have unit65 : ¬ (z 65 = true) := by
    simpa [neg24, neg23, neg0] using c372
  have unit66 : (z 66 = true) := by
    simpa [neg19, neg0, neg9] using c421
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg19, neg0] using c468
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c360
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c309
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, neg0] using c415
  have unit126 : (z 126 = true) := by
    simpa [unit125, neg19] using c517
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, neg10] using c266
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit127 : (z 127 = true) := by
    simpa [neg18, unit125, unit69] using c569
  have unit128 : (z 128 = true) := by
    simpa [unit70, unit127, unit126] using c621
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, neg8] using c116
  have unit185 : (z 185 = true) := by
    simpa [neg17, neg18, unit127] using c627
  have unit129 : (z 129 = true) := by
    simpa [unit71, unit128, unit127] using c671
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg16, unit185] using c726
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg16, unit72, unit128] using c722
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, neg3, neg7] using c2816
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg16] using c775
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, neg3] using c2760
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit131, unit187, unit188] using c828
  have unit133 : (z 133 = true) := by
    simpa [unit189, unit131, unit75] using c869
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, neg1] using c2666
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit189, neg15, neg14] using c886
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit187] using c3305
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit308, unit307, neg16, unit189, neg13, neg15] using c3041
  have unit191 : (z 191 = true) := by
    simpa [unit247, unit189, unit133] using c927
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit167 : (z 167 = true) := by
    simpa [neg2, neg4, unit111] using c2669
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit166 : (z 166 = true) := by
    simpa [unit110, unit167, neg1] using c2620
  have unit249 : (z 249 = true) := by
    simpa [neg13, unit247] using c983
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit192 : (z 192 = true) := by
    simpa [neg13, unit190, unit134] using c977
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit192, unit134] using c1024
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit77, unit78, unit135] using c1015
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit222 : (z 222 = true) := by
    simpa [neg5, neg6, unit166] using c2577
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit250 : (z 250 = true) := by
    simpa [neg11, neg13, unit192] using c1035
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit79, unit78] using c1060
  have unit81 : (z 81 = true) := by
    simpa [unit80, unit79] using c1109
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg22, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit165] using c2516
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  have unit138 : (z 138 = true) := by
    simpa [unit80, unit137, unit136] using c1121
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit195, unit81, unit137] using c1172
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit80, unit81, unit138] using c1165
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg22, unit278] using c2487
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit163 : (z 163 = true) := by
    simpa [unit107, unit164, unit165] using c2470
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit109] using c2901
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit249, unit252, unit251, neg12, neg11, unit308, neg16, unit189, neg13, neg15] using c3043
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit82, unit81] using c1210
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit162 : (z 162 = true) := by
    simpa [unit106, unit163, unit164] using c2420
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1259
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg21, neg20] using c2395
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit162] using c2366
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit140, unit196, unit197] using c1278
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit141] using c1315
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit85, unit84] using c1360
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, neg20] using c2342
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit218, unit162] using c2323
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit159 : (z 159 = true) := by
    simpa [unit103, unit160, unit161] using c2270
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit142 : (z 142 = true) := by
    simpa [unit198, unit140, unit84] using c1319
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit195, unit256, unit254, unit251, unit196, unit313, unit189, unit249, neg13, neg16, neg15] using c2955
  have unit143 : (z 143 = true) := by
    simpa [unit85, unit142, unit141] using c1371
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit87 : (z 87 = true) := by
    simpa [unit86, unit85] using c1409
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit273, unit159, unit217] using c2230
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit258, unit144, unit200] using c1480
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit86, unit87, unit144] using c1465
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit202, unit258, unit259] using c1536
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c1526
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit88, unit87] using c1510
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit260, unit316, unit317] using c1594
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c1584
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c1633
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c1575
  have unit147 : (z 147 = true) := by
    simpa [unit89, unit146, unit145] using c1571
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit214, unit272, unit271] using c2137
  have unit212 : (z 212 = true) := by
    simpa [unit270, unit214, unit156] using c2077
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit154 : (z 154 = true) := by
    simpa [unit98, unit155, unit156] using c2020
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit318, unit317] using c1642
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit318] using c1691
  have unit205 : (z 205 = true) := by
    simpa [unit261, unit203, unit147] using c1627
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit263 : (z 263 = true) := by
    simpa [unit319, unit261, unit205] using c1685
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit320, unit262] using c1740
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit263, unit205] using c1732
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit264, unit206] using c1782
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit210, unit96, unit154] using c1922
  simpa [unit152, unit210, unit209, unit208] using c1879

theorem derive57_3557 (z : ℕ → Bool)
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    : (z 58 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 120 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit59 : ¬ (z 59 = true) := by
    simpa [neg0, neg2] using c6
  have unit60 : (z 60 = true) := by
    simpa [unit59, neg0] using c57
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, neg3] using c115
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c160
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c209
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, neg4] using c265
  simpa [unit64, unit63, neg1] using c310

theorem derive57_3558 (z : ℕ → Bool)
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c3519 : ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true) ∨ ¬ (z 217 = true) ∨ (z 163 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 222 = true) ∨ (z 166 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 217 = true) ∨ (z 215 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 277 = true) ∨ (z 221 = true) ∨ (z 222 = true) ∨ (z 166 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg5, neg0] using c2326
  have unit163 : (z 163 = true) := by
    simpa [neg2, neg3, neg1, neg0, neg4, neg5, neg8, neg9] using c3519
  simpa [neg6, unit219, neg7, unit163] using c2427

theorem derive57_3559 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c3365 : ¬ (z 273 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c3558 : ¬ (z 217 = true) ∨ (z 215 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 274 = true) ∨ (z 218 = true) ∨ (z 277 = true) ∨ (z 221 = true) ∨ (z 222 = true) ∨ (z 166 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c3334 : (z 273 = true) ∨ ¬ (z 275 = true) ∨ (z 329 = true) ∨ ¬ (z 212 = true) ∨ (z 218 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 219 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    : (z 215 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 168 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit278 : (z 278 = true) := by
    simpa [neg14, neg12] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg6, neg8] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg14, unit278] using c2487
  have unit275 : (z 275 = true) := by
    simpa [neg5, unit277] using c2383
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg5, neg6, neg8, neg10, neg12] using c3366
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg5, unit275] using c2337
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg0, unit275, neg4, neg5] using c3365
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg0, neg1, neg2, unit274, unit218, unit277, unit221, neg6, neg7] using c3558
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg0, unit273, unit272] using c2187
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg4, neg3] using c2245
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c2325
  simpa [unit273, unit275, unit329, neg1, unit218, unit271, unit272, unit219, neg6, neg7, neg9, neg8, neg10, neg11, neg12, neg13, neg14] using c3334

theorem derive57_3560 (z : ℕ → Bool)
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c3539 : (z 314 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 260 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c3368 : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    : (z 260 = true) ∨ (z 153 = true) ∨ (z 208 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 310 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 319 = true) ∨ (z 248 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg12, neg4] using c1784
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg14, unit265, neg15] using c1885
  have unit207 : (z 207 = true) := by
    simpa [neg2, unit209] using c1825
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg3, neg16, neg13] using c1645
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, neg13] using c1592
  have unit262 : (z 262 = true) := by
    simpa [neg3, neg0] using c1633
  have unit206 : (z 206 = true) := by
    simpa [neg12, neg4, unit262] using c1737
  have unit205 : (z 205 = true) := by
    simpa [neg3, unit262, neg4] using c1686
  have unit150 : (z 150 = true) := by
    simpa [neg2, unit207, unit206] using c1779
  have unit314 : (z 314 = true) := by
    simpa [unit150, unit205, unit206, neg0, unit316, unit317, neg3, neg5, neg10, neg11, neg9, neg6, neg8, neg7, neg17, neg18] using c3539
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit262, neg2, unit265, neg12, neg13, neg14, neg15, unit314, neg16] using c3368
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c1818
  simpa [unit152, unit151, neg1] using c1867

theorem derive57_3561 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c3528 : ¬ (z 261 = true) ∨ ¬ (z 263 = true) ∨ (z 320 = true) ∨ (z 319 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3560 : (z 260 = true) ∨ (z 153 = true) ∨ (z 208 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 310 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 319 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c3531 : (z 255 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 315 = true) ∨ (z 316 = true) ∨ (z 261 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c3535 : (z 259 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 310 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 211 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit210 : (z 210 = true) := by
    simpa [neg8, neg11] using c1975
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg17, unit343] using c150
  have unit269 : (z 269 = true) := by
    simpa [neg12, neg14] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg11, neg12, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg9] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg10, neg9] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg13, unit321, unit322, unit266, unit267, neg11] using c3526
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg17, unit320, unit322] using c1793
  have unit318 : (z 318 = true) := by
    simpa [neg13, unit320] using c1691
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg0] using c1784
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit320, neg13, neg11, neg9, neg10, neg12, neg14, neg15, neg17] using c3528
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, unit265, unit267] using c1885
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg13, unit318] using c1645
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit267, unit209, neg8] using c1927
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit260 : (z 260 = true) := by
    simpa [unit153, unit208, unit261, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, unit264, unit318, unit323, unit267, neg13, neg16, neg17] using c3560
  have unit255 : (z 255 = true) := by
    simpa [unit260, unit315, unit316, unit261, neg6, neg7, neg5] using c3531
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c1634
  have unit254 : (z 254 = true) := by
    simpa [neg6, unit255] using c1284
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit320, unit262, unit264] using c1735
  have unit312 : (z 312 = true) := by
    simpa [unit344, neg2, unit254] using c1293
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c1726
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg7, unit312] using c1392
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg6] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg17, unit314, unit316] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit256, unit255, unit317, unit261, neg7] using c3535
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit258, unit259] using c1484
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit259, unit260] using c1536
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit260, unit259] using c1587
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit259, unit203] using c1531
  have unit147 : (z 147 = true) := by
    simpa [unit205, unit204, unit203] using c1629
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit257, unit199, unit201] using c1430
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit258, unit200, unit202] using c1480
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit202] using c1523
  simpa [unit146, unit145, unit147] using c1568

theorem derive57_3563 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c3561 : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 310 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 211 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c3527 : (z 195 = true) ∨ ¬ (z 318 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true))
    : ¬ (z 249 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 211 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit269 : (z 269 = true) := by
    simpa [neg11, neg13] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg10, neg11, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg19, unit343] using c150
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg8] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg9, neg8] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg12, unit321, unit322, unit266, unit267, neg10] using c3526
  have unit318 : (z 318 = true) := by
    simpa [neg12, unit320] using c1691
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg15, neg0] using c984
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg3, neg1, neg0, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg19] using c3561
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg16, neg17, unit247] using c885
  simpa [unit195, unit318, neg12, neg5, neg10, neg8, neg9, neg11, neg13, neg14, neg6, neg4, neg1, neg2, neg0, unit189, neg15, neg18, neg17, neg19] using c3527

theorem derive57_3564 (z : ℕ → Bool)
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    : ¬ (z 127 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 125 = true) ∨ (z 183 = true) ∨ (z 124 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit126 : (z 126 = true) := by
    simpa [neg2, neg0] using c568
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg3, neg2, neg0] using c572
  have unit68 : (z 68 = true) := by
    simpa [neg4, neg2, unit126] using c520
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit69, unit68, neg2] using c516
  simpa [unit67, neg1, unit68] using c460

theorem derive57_3565 (z : ℕ → Bool)
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c3560 : (z 260 = true) ∨ (z 153 = true) ∨ (z 208 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ (z 310 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 319 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c3539 : (z 314 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 260 = true) ∨ (z 316 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c3368 : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 212 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit262 : (z 262 = true) := by
    simpa [neg3, neg1] using c1633
  have unit205 : (z 205 = true) := by
    simpa [neg3, unit262, neg4] using c1686
  have unit206 : (z 206 = true) := by
    simpa [neg8, neg4, unit262] using c1737
  have unit207 : (z 207 = true) := by
    simpa [unit206, neg4, unit205] using c1732
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg3, neg13, neg9] using c1645
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, neg9] using c1592
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg8, neg4] using c1784
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg10, unit265, neg11] using c1885
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg0] using c1875
  have unit153 : (z 153 = true) := by
    simpa [neg1, neg0, neg3, neg4, neg5, neg15, neg17, neg16, neg14, neg6, neg7, neg8, neg9, neg10, neg11, neg13, neg18, neg19] using c3560
  have unit150 : (z 150 = true) := by
    simpa [neg0, unit207, unit206] using c1779
  have unit154 : (z 154 = true) := by
    simpa [neg12, neg2, unit210] using c1979
  have unit314 : (z 314 = true) := by
    simpa [unit150, unit205, unit206, neg1, unit316, unit317, neg3, neg5, neg6, neg7, neg14, neg15, neg16, neg17, neg18, neg19] using c3539
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit210, unit154] using c1923
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit262, neg0, unit265, neg8, neg9, neg10, neg11, unit314, neg13] using c3368
  simpa [unit151, unit150, unit152] using c1818

theorem derive57_3566 (z : ℕ → Bool)
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c3565 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 212 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c3530 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 154 = true) ∨ (z 264 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    : (z 260 = true) ∨ ¬ (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 268 = true) ∨ (z 212 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg7, neg3] using c1784
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg9, unit265, neg10] using c1885
  have unit262 : (z 262 = true) := by
    simpa [neg2, neg0] using c1633
  have unit208 : (z 208 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3565
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit209, unit208] using c1876
  have unit154 : (z 154 = true) := by
    simpa [unit262, neg2, neg3, unit208, unit209, neg7] using c3530
  simpa [neg11, unit210, neg12, unit154] using c1977

theorem derive57_3567 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c3528 : ¬ (z 261 = true) ∨ ¬ (z 263 = true) ∨ (z 320 = true) ∨ (z 319 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c3563 : ¬ (z 249 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 211 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c3566 : (z 260 = true) ∨ ¬ (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ (z 268 = true) ∨ (z 212 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 345 = true))
    (c3531 : (z 255 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 315 = true) ∨ (z 316 = true) ∨ (z 261 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c3535 : (z 259 = true) ∨ (z 258 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true) ∨ (z 317 = true) ∨ (z 261 = true) ∨ (z 313 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1480 : (z 258 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c3534 : ¬ (z 259 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 206 = true) ∨ ¬ (z 260 = true) ∨ (z 261 = true))
    (c1827 : (z 265 = true) ∨ (z 207 = true) ∨ (z 209 = true) ∨ ¬ (z 151 = true))
    (c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg19, unit343] using c150
  have unit269 : (z 269 = true) := by
    simpa [neg7, neg13] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg6, neg7, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg4] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg5, neg4] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg8, unit321, unit322, unit266, unit267, neg6] using c3526
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg19, unit320, unit322] using c1793
  have unit318 : (z 318 = true) := by
    simpa [neg8, unit320] using c1691
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg0] using c1784
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit320, neg8, neg6, neg4, neg5, neg7, neg13, neg14, neg19] using c3528
  have unit211 : (z 211 = true) := by
    simpa [neg12, neg10, neg11, neg0, neg9, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3563
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, unit265, unit267] using c1885
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg8, unit318] using c1645
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit260 : (z 260 = true) := by
    simpa [unit211, unit261, neg0, neg1, neg2, neg3, unit264, unit318, unit323, unit267, unit268, neg6, neg8, neg9, neg10, neg11, neg12, neg15, neg19] using c3566
  have unit255 : (z 255 = true) := by
    simpa [unit260, unit315, unit316, unit261, neg2, neg3, neg9] using c3531
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c1634
  have unit254 : (z 254 = true) := by
    simpa [neg2, unit255] using c1284
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit320, unit262, unit264] using c1735
  have unit312 : (z 312 = true) := by
    simpa [unit344, neg10, unit254] using c1293
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg3, unit312] using c1392
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg2] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg19, unit314, unit316] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit256, unit255, unit317, unit261, neg3] using c3535
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit258, unit259] using c1484
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit259, unit260] using c1536
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit260, unit259] using c1587
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit259, unit203] using c1531
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit257, unit199, unit201] using c1430
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit258, unit200, unit202] using c1480
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit202] using c1523
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit146, unit145] using c1568
  have unit205 : (z 205 = true) := by
    simpa [unit147, unit204, unit203] using c1629
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit146] using c1617
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit206, unit205] using c1726
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit259, unit205, unit258, unit206, unit260, unit261] using c3534
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit265, unit207, unit209] using c1827
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit149, unit148] using c1718
  simpa [unit150, unit149, unit151] using c1767

theorem derive57_3568 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c3527 : (z 195 = true) ∨ ¬ (z 318 = true) ∨ (z 319 = true) ∨ ¬ (z 253 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 313 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 345 = true))
    (c3567 : ¬ (z 263 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3376 : ¬ (z 265 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1685 : (z 319 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c3541 : ¬ (z 206 = true) ∨ (z 202 = true) ∨ ¬ (z 207 = true) ∨ (z 205 = true) ∨ ¬ (z 208 = true) ∨ (z 260 = true) ∨ (z 264 = true))
    (c1778 : (z 150 = true) ∨ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 208 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c3542 : (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 199 = true) ∨ (z 257 = true) ∨ (z 202 = true) ∨ (z 205 = true))
    (c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1578 : (z 146 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1472 : (z 201 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1722 : (z 206 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1718 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1522 : (z 202 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c1672 : (z 205 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    : ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg18, unit343] using c150
  have unit269 : (z 269 = true) := by
    simpa [neg5, neg12] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, neg5, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg2] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg3, neg2] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg6, unit321, unit322, unit266, unit267, neg4] using c3526
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg18, unit320, unit322] using c1793
  have unit318 : (z 318 = true) := by
    simpa [neg6, unit320] using c1691
  have unit195 : (z 195 = true) := by
    simpa [unit318, neg6, neg0, neg4, neg2, neg3, neg5, neg12, neg13, neg1, neg7, neg8, neg9, neg10, neg11, neg14, neg17, neg16, neg18] using c3527
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit195, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3567
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c1733
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c1783
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg4, neg2, neg3, neg5, neg12, unit262, unit320, neg13, neg6, neg18] using c3353
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c1634
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit265, unit266, neg4, unit264, unit320, neg2, neg3, neg5, neg12, neg13, neg6, neg18] using c3376
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit266, unit265] using c1887
  have unit208 : (z 208 = true) := by
    simpa [unit264, unit265, unit266] using c1836
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg6, unit318] using c1645
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg6, unit261, unit263] using c1685
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  have unit312 : (z 312 = true) := by
    simpa [neg1, unit314] using c1391
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit255 : (z 255 = true) := by
    simpa [neg1, unit312, neg7] using c1345
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, neg0] using c3274
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg18, unit314, unit316] using c1493
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit258, unit259] using c1484
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit316, unit258, unit260] using c1535
  have unit199 : (z 199 = true) := by
    simpa [unit257, unit256, unit255] using c1387
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit202, unit207, unit205, unit208, unit260, unit264] using c3541
  have unit150 : (z 150 = true) := by
    simpa [unit206, unit207, unit208] using c1778
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit147 : (z 147 = true) := by
    simpa [unit204, unit199, unit257, unit202, unit205] using c3542
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit205, unit147] using c1627
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c1526
  have unit146 : (z 146 = true) := by
    simpa [unit202, unit203, unit204] using c1578
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c1475
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit203, unit147] using c1573
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit143 : (z 143 = true) := by
    simpa [unit201, unit200, unit199] using c1429
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit145] using c1468
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit201, unit143, unit145] using c1472
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit206, unit148, unit150] using c1722
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit150] using c1718
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit202, unit144, unit146] using c1522
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit205, unit147, unit149] using c1672
  have unit89 : (z 89 = true) := by
    simpa [unit88, unit87] using c1509
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1659
  simpa [unit88, unit89, unit146, unit90] using c1565

theorem derive57_3569 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c3526 : ¬ (z 320 = true) ∨ (z 319 = true) ∨ ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 212 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c3568 : ¬ (z 253 = true) ∨ (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c3115 : ¬ (z 257 = true) ∨ ¬ (z 255 = true) ∨ (z 254 = true) ∨ (z 195 = true) ∨ ¬ (z 249 = true) ∨ (z 313 = true) ∨ (z 251 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 189 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c3114 : (z 317 = true) ∨ ¬ (z 255 = true) ∨ (z 195 = true) ∨ (z 254 = true) ∨ ¬ (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ ¬ (z 343 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c3524 : ¬ (z 318 = true) ∨ (z 319 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 345 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    : (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 310 = true) ∨ (z 309 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit269 : (z 269 = true) := by
    simpa [neg4, neg11] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg3, neg4, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg17, unit343] using c150
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit344, unit266, neg1] using c1896
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg2, neg1] using c1945
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg5, unit321, unit322, unit266, unit267, neg3] using c3526
  have unit318 : (z 318 = true) := by
    simpa [neg5, unit320] using c1691
  have unit311 : (z 311 = true) := by
    simpa [neg6, neg7] using c1241
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, unit311, neg6, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c3568
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg7, neg8, unit253] using c1185
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, neg8] using c3288
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, neg6, unit311] using c1294
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit255, unit254, unit195, neg9, neg0, neg8, neg13, neg16, neg15, neg10] using c3115
  have unit314 : (z 314 = true) := by
    simpa [neg0, unit312] using c1391
  have unit317 : (z 317 = true) := by
    simpa [unit255, unit195, unit254, unit314, neg0, neg9, neg8, neg10, neg13, neg15, neg16, unit343] using c3114
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, neg0, unit314] using c1444
  have unit316 : (z 316 = true) := by
    simpa [unit318, neg5, unit317, neg3, neg1, neg2, neg4, neg11, neg12, neg17] using c3524
  simpa [unit315, unit314, unit316] using c1492

theorem derive57_3570 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c3041 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c3042 : ¬ (z 252 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 313 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c3043 : ¬ (z 249 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    : ¬ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg3, neg4] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg3] using c1091
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit308, unit307, neg7, neg2, neg5, neg6] using c3041
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit310, unit251, neg4, neg3, neg0, neg5, neg6] using c3042
  simpa [neg1, unit252, unit251, neg4, neg3, unit308, neg0, neg7, neg2, neg5, neg6] using c3043

theorem derive57_3571 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c3556 : ¬ (z 123 = true) ∨ ¬ (z 168 = true) ∨ (z 225 = true) ∨ ¬ (z 114 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 120 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ (z 183 = true) ∨ (z 124 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ ¬ (z 121 = true) ∨ (z 179 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c3557 : (z 58 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 120 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c3332 : ¬ (z 166 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true) ∨ (z 224 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c3365 : ¬ (z 273 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c3564 : ¬ (z 127 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 125 = true) ∨ (z 183 = true) ∨ (z 124 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c2939 : ¬ (z 187 = true) ∨ ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c3041 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c3570 : ¬ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c3559 : (z 215 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 168 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3569 : (z 313 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 212 = true) ∨ (z 270 = true) ∨ (z 319 = true) ∨ (z 310 = true) ∨ (z 309 = true) ∨ (z 251 = true) ∨ ¬ (z 249 = true) ∨ (z 189 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c3341 : ¬ (z 219 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c3344 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 319 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c3343 : (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 319 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    : (z 170 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 120 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 124 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 115 = true) ∨ (z 227 = true) ∨ ¬ (z 121 = true) ∨ (z 179 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit278 : (z 278 = true) := by
    simpa [neg23, neg1] using c2533
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg10, neg11] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg10] using c1091
  have unit333 : (z 333 = true) := by
    simpa [neg21, neg22] using c2441
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg29, unit343] using c150
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg0, neg3] using c2768
  have unit114 : (z 114 = true) := by
    simpa [neg0, neg3, neg25] using c2820
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit169, neg26, neg24] using c2729
  have unit168 : (z 168 = true) := by
    simpa [unit169, neg0] using c2717
  have unit223 : (z 223 = true) := by
    simpa [neg2, unit225] using c2625
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit168, unit225, unit114, unit169, neg1, neg2, neg3, neg4, neg8, neg9, neg10, neg11, neg12, neg14, neg15, neg16, neg17, neg19, neg20, unit333, neg21, neg23, neg27, neg28] using c3556
  have unit65 : (z 65 = true) := by
    simpa [unit123, neg8, neg27] using c371
  have unit125 : (z 125 = true) := by
    simpa [neg20, unit123] using c467
  have unit58 : (z 58 = true) := by
    simpa [unit65, unit114, neg4, neg9] using c3557
  have unit59 : (z 59 = true) := by
    simpa [unit58, neg25, unit114] using c12
  have unit113 : (z 113 = true) := by
    simpa [unit114, neg3, unit58] using c2815
  have unit60 : (z 60 = true) := by
    simpa [unit59, neg6, unit58] using c64
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit113, unit168, unit169, neg2] using c3332
  have unit61 : (z 61 = true) := by
    simpa [unit60, neg4, unit59] using c116
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, neg2, unit223] using c2579
  have unit62 : (z 62 = true) := by
    simpa [unit61, neg5, unit60] using c166
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit63 : (z 63 = true) := by
    simpa [unit62, neg7, unit61] using c216
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg23, unit278] using c2487
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg21, unit220, unit278] using c2438
  have unit64 : (z 64 = true) := by
    simpa [unit63, neg9, unit62] using c266
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg21, unit333] using c2395
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit222, unit223, unit225, neg1] using c3366
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit66 : (z 66 = true) := by
    simpa [unit65, neg8, unit64] using c366
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit331, unit276, unit277, unit222, unit166, unit168, unit223, unit225, unit169, neg1] using c3349
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit215, unit275, unit331, unit276] using c3365
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit66, unit125, neg19, neg20] using c3564
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit127, neg19, neg18] using c628
  have unit187 : (z 187 = true) := by
    simpa [neg16, unit185] using c725
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit187, neg12, neg14, neg16, neg15, neg19, neg17] using c2939
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg13, neg15, unit247] using c885
  have unit249 : (z 249 = true) := by
    simpa [neg12, unit247] using c983
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit308, unit307, neg16, unit189, neg12, neg15] using c3041
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit249, unit189, neg10, neg11, neg12, neg15, neg16] using c3570
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit215, unit270, unit330, unit331, unit276, unit222, unit166, unit223, unit168, unit225, unit169, neg1, neg22, neg23] using c3559
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit319 : (z 319 = true) := by
    simpa [unit313, unit324, unit325, unit212, unit270, unit310, unit309, unit251, unit249, unit189, unit271, unit215, neg12, neg13, neg15, neg16, neg29] using c3569
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit319, unit330, unit331, unit276, unit222, unit166, unit168, unit223, unit225, unit169, neg1, neg22, neg23] using c3341
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit324, unit325, unit269, unit270, unit319] using c3344
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit215] using c2125
  have unit216 : (z 216 = true) := by
    simpa [unit327, unit328, unit273, unit274, unit217, unit218, unit319] using c3343
  simpa [unit215, unit214, unit216] using c2176

theorem derive57_3572 (z : ℕ → Bool)
    (c3461 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    : ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 266 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit320 : (z 320 = true) := by
    simpa [neg2, neg1] using c3461
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg4, neg2, neg0] using c1746
  have unit264 : (z 264 = true) := by
    simpa [neg1, neg0, unit320] using c1795
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit263, unit264, neg0] using c1789
  simpa [unit265, unit264, neg3] using c1834

theorem derive57_3573 (z : ℕ → Bool)
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c3572 : ¬ (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 266 = true) ∨ (z 344 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    : ¬ (z 324 = true) ∨ ¬ (z 319 = true) ∨ (z 331 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, neg4] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, neg3] using c1933
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg7, unit266, neg0] using c1896
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, neg1, unit266, neg7] using c3572
  have unit323 : (z 323 = true) := by
    simpa [unit322, unit321] using c1841
  have unit325 : (z 325 = true) := by
    simpa [unit267, neg0, unit323] using c1945
  have unit327 : ¬ (z 327 = true) := by
    simpa [neg7, neg4, unit325] using c2046
  have unit326 : (z 326 = true) := by
    simpa [neg3, unit325, neg0] using c1995
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit327, unit326] using c2092
  have unit329 : (z 329 = true) := by
    simpa [unit328, unit327] using c2141
  have unit330 : (z 330 = true) := by
    simpa [neg7, unit328, neg6] using c2193
  simpa [neg5, neg2, unit330, unit329] using c2245

theorem derive57_3574 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1847 : (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    : ¬ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg4, neg3, neg0] using c1890
  have unit321 : (z 321 = true) := by
    simpa [neg1, unit343, neg0] using c1847
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, neg3] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  simpa [neg5, unit263, neg2, unit321] using c1746

theorem derive57_3575 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c3573 : ¬ (z 324 = true) ∨ ¬ (z 319 = true) ∨ (z 331 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 344 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c3574 : ¬ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 266 = true) ∨ (z 267 = true) ∨ (z 344 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1994 : (z 268 = true) ∨ (z 324 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 326 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2147 : (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 329 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    : ¬ (z 319 = true) ∨ (z 331 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg2, neg3] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, neg2] using c1933
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c3573
  have unit322 : (z 322 = true) := by
    simpa [neg6, unit324, unit266] using c1893
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, neg0, unit266, unit267, neg6] using c3574
  have unit325 : (z 325 = true) := by
    simpa [unit324, unit323] using c1941
  have unit327 : ¬ (z 327 = true) := by
    simpa [neg6, neg3, unit325] using c2046
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg2, unit324, unit325] using c1994
  have unit328 : (z 328 = true) := by
    simpa [unit327, unit326] using c2091
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit327, unit328, unit343] using c2147
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg6, neg5, unit328] using c2196
  simpa [unit330, unit329, neg1] using c2241

theorem derive57_3580 (z : ℕ → Bool)
    (c3041 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c3030 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    (c2939 : ¬ (z 187 = true) ∨ ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit189 : (z 189 = true) := by
    simpa [neg0, neg1, neg2, neg7, neg3, neg6] using c3041
  have unit252 : (z 252 = true) := by
    simpa [neg0, neg1, neg3] using c3030
  have unit247 : (z 247 = true) := by
    simpa [neg4, neg6, unit189] using c885
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg1, unit252] using c1139
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit247, neg3, neg5, neg7, neg6, neg10, neg8] using c2939
  have unit190 : (z 190 = true) := by
    simpa [neg3, unit247, neg5] using c937
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit247] using c984
  have unit185 : (z 185 = true) := by
    simpa [neg7, unit187] using c725
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg7] using c775
  have unit131 : (z 131 = true) := by
    simpa [unit187, unit188, unit189] using c828
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit250, neg0] using c1086
  have unit127 : (z 127 = true) := by
    simpa [neg10, neg9, unit185] using c628
  have unit128 : (z 128 = true) := by
    simpa [neg7, unit185, neg9] using c679
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, unit127] using c674
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit131] using c768
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit249, unit191, unit193] using c1030
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit191, unit133] using c974
  simpa [unit134, unit133, unit190, unit132] using c924

theorem derive57_3582 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c3042 : ¬ (z 252 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 313 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    : ¬ (z 313 = true) ∨ (z 251 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, neg3] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg2] using c1091
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit310, neg1, neg3, neg2, neg0, neg4, neg5] using c3042
  have unit254 : (z 254 = true) := by
    simpa [neg2, neg1, neg0, neg3] using c2919
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg6, unit311, neg0] using c1346
  have unit253 : (z 253 = true) := by
    simpa [unit252, neg1] using c1183
  simpa [unit255, unit254, unit311, unit253] using c1290

theorem derive57_3585 (z : ℕ → Bool)
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1929 : (z 153 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    : ¬ (z 208 = true) ∨ (z 156 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit209 : (z 209 = true) := by
    simpa [neg0, neg2] using c1876
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg4, neg0, neg2] using c1880
  have unit153 : (z 153 = true) := by
    simpa [neg3, neg2, unit209] using c1929
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit152, unit153, neg2] using c1923
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, unit153] using c1968
  simpa [unit155, unit154, neg1] using c2017

theorem derive57_3587 (z : ℕ → Bool)
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2673 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true))
    (c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2572 : (z 223 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2609 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2665 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 112 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    : (z 223 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 281 = true) ∨ (z 228 = true) ∨ (z 227 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit226 : (z 226 = true) := by
    simpa [neg8, neg7] using c2775
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg0, neg4, neg6] using c2586
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg0, neg2] using c2576
  have unit278 : (z 278 = true) := by
    simpa [neg4, unit280] using c2533
  have unit225 : (z 225 = true) := by
    simpa [unit224, neg0] using c2625
  have unit221 : (z 221 = true) := by
    simpa [neg4, unit278, neg3] using c2487
  have unit169 : (z 169 = true) := by
    simpa [neg8, unit226, unit225] using c2729
  have unit168 : (z 168 = true) := by
    simpa [unit224, unit225, unit226] using c2678
  have unit165 : (z 165 = true) := by
    simpa [neg0, neg2, unit221] using c2529
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit226, unit168] using c2724
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit225, unit169] using c2673
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit224, neg1, unit168] using c2622
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg0, unit165, unit167] using c2572
  have unit171 : (z 171 = true) := by
    simpa [unit170, neg5] using c2818
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg7, unit170, neg5] using c2822
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c2609
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg8, unit169, unit171] using c2772
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit168] using c2665
  simpa [unit113, unit112, unit114] using c2759

theorem derive57_3588 (z : ℕ → Bool)
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    : ¬ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ (z 276 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 338 = true) ∨ ¬ (z 226 = true) ∨ (z 282 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit280 : (z 280 = true) := by
    simpa [neg7, neg9, neg0] using c2635
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg9, neg0, neg8] using c2680
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, neg0, neg2] using c2624
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg6, unit280] using c2534
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, neg2, neg1] using c2574
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg5, neg4, unit278] using c2435
  have unit221 : (z 221 = true) := by
    simpa [unit165, neg3, neg1] using c2528
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, neg2] using c2518
  simpa [unit164, unit220, unit221, neg3] using c2478

theorem derive57_3599 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c3023 : ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ (z 128 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c347 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    : (z 242 = true) ∨ ¬ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit184 : (z 184 = true) := by
    simpa [neg1, neg6] using c3024
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg7, unit343] using c150
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg6, neg0, neg5] using c736
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg0, neg4, neg3] using c695
  have unit240 : (z 240 = true) := by
    simpa [unit298, neg0, unit184] using c635
  have unit241 : (z 241 = true) := by
    simpa [neg0, unit243] using c683
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, neg3] using c642
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c591
  have unit182 : (z 182 = true) := by
    simpa [neg1, unit240, unit184] using c581
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit297, neg1, unit241] using c588
  have unit128 : (z 128 = true) := by
    simpa [unit184, unit241, neg1, neg6] using c3023
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, unit297, unit296] using c545
  have unit237 : (z 237 = true) := by
    simpa [neg2, unit239] using c483
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c492
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit343, unit293] using c347
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit344, unit292, unit294] using c393
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg2] using c435
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg7, unit234] using c3551
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit181, unit182] using c478
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit239, unit181, neg1] using c530
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  simpa [unit126, unit127, unit184, unit128] using c623

theorem derive57_3600 (z : ℕ → Bool)
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c3599 : (z 242 = true) ∨ ¬ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    : ¬ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 186 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit184 : (z 184 = true) := by
    simpa [neg0, neg5] using c3024
  have unit242 : (z 242 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c3599
  have unit241 : (z 241 = true) := by
    simpa [unit242, neg2, neg4] using c3091
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg5, unit242, unit184] using c682
  simpa [unit185, unit184, unit241, neg0] using c632

theorem derive57_3605 (z : ℕ → Bool)
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    : (z 240 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit239 : (z 239 = true) := by
    simpa [neg2, neg0] using c533
  simpa [neg0, unit239, neg1] using c584

theorem derive57_3606 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c3605 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c3600 : ¬ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 186 = true) ∨ (z 345 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c680 : (z 242 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c347 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 293 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3553 : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c3510 : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c2914 : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c324 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 120 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c3554 : ¬ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 121 = true) ∨ (z 285 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c3555 : ¬ (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c3588 : ¬ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ (z 276 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 338 = true) ∨ ¬ (z 226 = true) ∨ (z 282 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3299 : ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2903 : ¬ (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c2195 : (z 272 = true) ∨ (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 328 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true))
    (c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c1548 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 315 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1579 : (z 146 = true) ∨ (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 202 = true))
    (c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2028 : (z 155 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c1985 : (z 325 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1680 : (z 262 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1827 : (z 265 = true) ∨ (z 207 = true) ∨ (z 209 = true) ∨ ¬ (z 151 = true))
    : (z 345 = true) ∨ ¬ (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit185 : (z 185 = true) := by
    simpa [neg1, neg4, neg5] using c632
  have unit240 : (z 240 = true) := by
    simpa [neg4, neg6] using c3605
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg2, neg4, unit240] using c640
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg2, neg4] using c684
  have unit244 : (z 244 = true) := by
    simpa [unit243, neg2] using c733
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg0, unit343] using c150
  have unit296 : (z 296 = true) := by
    simpa [neg0, unit298, unit240] using c593
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg6, unit296, unit240] using c539
  have unit237 : (z 237 = true) := by
    simpa [neg6, unit239] using c483
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit240, neg4] using c589
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, unit297, unit296] using c545
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg2, unit298, unit299] using c694
  have unit186 : (z 186 = true) := by
    simpa [neg5, neg6, unit299, unit300, unit244, neg0] using c3600
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c492
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg2, neg1, unit186] using c680
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit343, unit293] using c347
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit344, unit292, unit294] using c393
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg6] using c435
  have unit178 : (z 178 = true) := by
    simpa [neg6, unit234, unit235] using c3499
  have unit233 : (z 233 = true) := by
    simpa [unit234] using c3546
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, unit234] using c3551
  have unit177 : (z 177 = true) := by
    simpa [neg0, unit234] using c3553
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit181, neg3] using c478
  have unit121 : (z 121 = true) := by
    simpa [neg4, neg2, unit240, unit180, unit239, unit181] using c3510
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit234, unit178] using c281
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg4, neg2, unit240, unit239, unit181, unit180] using c2914
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit239, unit181, neg5] using c530
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit122, unit121, unit178] using c324
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit128] using c617
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, unit231, unit289] using c146
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c268
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c217
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit175] using c174
  have unit187 : (z 187 = true) := by
    simpa [unit129, unit186, unit185] using c729
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit229, unit172, unit173, unit176, unit121, unit285] using c3554
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c118
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : (z 245 = true) := by
    simpa [unit301, unit243, unit187] using c785
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit187] using c773
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit344, unit284, unit342] using c2796
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit229, unit172, unit173, unit174, unit121, unit177] using c3555
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit116, unit115, unit172] using c20
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit115] using c2818
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg0, unit246, unit302] using c896
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit190] using c923
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit225 : (z 225 = true) := by
    simpa [unit283, unit227, unit169] using c2727
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit192 : (z 192 = true) := by
    simpa [unit134, unit191, unit190] using c979
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit224 : (z 224 = true) := by
    simpa [unit168, unit225, unit226] using c2678
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit193 : (z 193 = true) := by
    simpa [unit135, unit192, unit191] using c1029
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit276 : (z 276 = true) := by
    simpa [unit224, unit223, unit166, unit222, unit334, unit279, unit338, unit226, unit282] using c3588
  have unit221 : (z 221 = true) := by
    simpa [unit165, unit222, unit223] using c2528
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit251 : (z 251 = true) := by
    simpa [unit307, unit249, unit193] using c1085
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit193] using c1073
  have unit332 : (z 332 = true) := by
    simpa [neg0, unit334, unit276] using c2393
  have unit277 : (z 277 = true) := by
    simpa [unit335, unit279, unit221] using c2485
  have unit220 : (z 220 = true) := by
    simpa [unit164, unit221, unit222] using c2478
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit194, unit250] using c1138
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit220] using c2424
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit276, unit220] using c2381
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit308, unit252, unit253] using c3299
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit196 : (z 196 = true) := by
    simpa [unit138, unit195, unit194] using c1179
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit253, unit139, unit195] using c1230
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit196] using c1223
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit194, unit252, unit196, unit197] using c2903
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, unit253, unit254] using c1286
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit160, unit217] using c2274
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit272, unit330, unit329] using c2195
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, unit199] using c1373
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142] using c1418
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, unit214] using c2124
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit270 : (z 270 = true) := by
    simpa [unit328, unit272, unit214] using c2135
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit316 : (z 316 = true) := by
    simpa [neg0, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit202] using c1523
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit343, unit315] using c1548
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit204 : (z 204 = true) := by
    simpa [unit146, unit203, unit202] using c1579
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit146, unit145] using c1568
  have unit211 : (z 211 = true) := by
    simpa [unit155, unit212, unit213] using c2028
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit344, unit260, unit316] using c1596
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit318, unit204, unit260] using c1638
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit146] using c1617
  have unit267 : (z 267 = true) := by
    simpa [unit325, unit269, unit211] using c1985
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit155, unit154, unit211] using c1974
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit154, unit212] using c1980
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c1684
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit262, unit148, unit204] using c1680
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit154] using c1918
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit210, unit268, unit267] using c1937
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c1733
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit206, unit264, unit208] using c1781
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c1867
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  simpa [unit265, unit207, unit209, unit151] using c1827

theorem derive57_3607 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c302 : (z 291 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c2862 : ¬ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 345 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : (z 344 = true) := by
    simpa [unit291, negated, unit343] using c302
  simpa [unit343, unit344, negated] using c2862

theorem derive57_3608 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3505 : (z 343 = true))
    (c150 : (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 344 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  simpa [unit345, negated, unit343] using c150

theorem derive57_3609 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3102 : ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 343 = true))
    (c647 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 299 = true))
    : ¬ (z 298 = true) ∨ (z 297 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit299 : (z 299 = true) := by
    simpa [neg0, unit343] using c3102
  simpa [neg1, neg0, unit343, unit299] using c647

theorem derive57_3610 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c3608 : ¬ (z 344 = true))
    (c3607 : ¬ (z 345 = true))
    (c3605 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c3609 : ¬ (z 298 = true) ∨ (z 297 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c347 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c2913 : ¬ (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c3606 : (z 345 = true) ∨ ¬ (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true) ∨ (z 238 = true))
    : (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit240 : (z 240 = true) := by
    simpa [neg1, neg2] using c3605
  have unit237 : (z 237 = true) := by
    simpa [neg2, neg0] using c483
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg0, unit240, neg1] using c589
  have unit183 : (z 183 = true) := by
    simpa [neg0, unit240, neg1] using c586
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297] using c3609
  have unit296 : (z 296 = true) := by
    simpa [unit345, unit298, unit240] using c593
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg0, unit297, unit296] using c545
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c492
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit343, unit293] using c347
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit344, unit292, unit294] using c393
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg2] using c435
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit345, unit234] using c3551
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit183] using c526
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit298, unit240, neg0, unit181] using c2913
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit240, unit182] using c582
  simpa [unit345, unit184, unit242, unit182, neg1, unit183, neg2] using c3606

theorem derive57_3611 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3608 : ¬ (z 344 = true))
    (c3505 : (z 343 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    : ¬ (z 239 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg2, neg0, neg1] using c539
  have unit236 : (z 236 = true) := by
    simpa [neg2, neg0] using c3018
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg2, neg0] using c484
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit343] using c3101
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c491
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit237, unit295, unit294] using c445
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit344, unit236, unit294] using c396
  simpa [unit292, unit291, unit293] using c341

theorem derive57_3612 (z : ℕ → Bool)
    (c3605 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true))
    (c3610 : (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 238 = true))
    (c3611 : ¬ (z 239 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true))
    : ¬ (z 241 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg1] using c3605
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg1] using c3610
  simpa [unit239, unit240, neg1] using c3611

theorem derive57_3613 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c3100 : ¬ (z 292 = true) ∨ (z 293 = true) ∨ ¬ (z 343 = true))
    (c347 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 293 = true))
    : ¬ (z 292 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit293 : (z 293 = true) := by
    simpa [negated, unit343] using c3100
  simpa [unit291, negated, unit343, unit293] using c347

theorem derive57_3614 (z : ℕ → Bool)
    (c3613 : ¬ (z 292 = true))
    (c3313 : ¬ (z 291 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    : (z 293 = true) := by
  by_contra negated
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  simpa [unit292, unit291, negated] using c341

theorem derive57_3615 (z : ℕ → Bool)
    (c3613 : ¬ (z 292 = true))
    (c3313 : ¬ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    : (z 290 = true) := by
  by_contra negated
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  simpa [unit291, negated, unit292] using c291

theorem derive57_3616 (z : ℕ → Bool)
    (c3608 : ¬ (z 344 = true))
    (c3613 : ¬ (z 292 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    : ¬ (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg2, neg1, neg0] using c440
  simpa [unit344, unit292, unit294, neg0] using c393

theorem derive57_3617 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c3326 : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c3571 : (z 170 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 120 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 124 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 115 = true) ∨ (z 227 = true) ∨ ¬ (z 121 = true) ∨ (z 179 = true) ∨ (z 345 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    : ¬ (z 123 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 124 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ (z 228 = true) ∨ ¬ (z 305 = true) ∨ (z 227 = true) ∨ (z 303 = true) ∨ ¬ (z 172 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit226 : (z 226 = true) := by
    simpa [neg15, neg13] using c2775
  have unit121 : (z 121 = true) := by
    simpa [neg23, neg24, neg22] using c329
  have unit122 : (z 122 = true) := by
    simpa [unit121, neg0] using c368
  have unit65 : ¬ (z 65 = true) := by
    simpa [neg23, unit121, neg0] using c372
  have unit66 : (z 66 = true) := by
    simpa [neg4, neg0, unit122] using c421
  have unit120 : (z 120 = true) := by
    simpa [unit121, neg24, unit122] using c323
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c360
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg22, unit121] using c273
  have unit116 : (z 116 = true) := by
    simpa [neg10, unit120, neg20] using c3325
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c309
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg21, unit120] using c223
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg20, unit119] using c173
  have unit171 : (z 171 = true) := by
    simpa [neg10, neg17, unit116] using c19
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, unit120] using c266
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit171, neg12, unit226, neg15] using c3326
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, neg12, neg11] using c2637
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit170 : (z 170 = true) := by
    simpa [unit280, unit224, unit171, unit117, unit118, unit116, unit119, unit122, unit120, neg1, neg14, neg2, neg16, neg3, neg18, neg5, neg25, neg6, neg19, neg4, neg7, neg8, neg9, unit226, neg10, neg15, unit121, neg23, unit345] using c3571
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg13, unit170, neg10] using c2822
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  simpa [unit58, unit114, unit59] using c5

theorem derive57_3618 (z : ℕ → Bool)
    (c3608 : ¬ (z 344 = true))
    (c3607 : ¬ (z 345 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c3564 : ¬ (z 127 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 125 = true) ∨ (z 183 = true) ∨ (z 124 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1071 : (z 79 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c2619 : (z 224 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1221 : (z 82 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1272 : (z 197 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1419 : (z 200 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 86 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2319 : (z 218 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 104 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2270 : (z 103 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    (c2220 : (z 102 = true) ∨ (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 160 = true))
    (c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true))
    (c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1610 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1715 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 93 = true))
    (c2022 : (z 212 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1771 : (z 93 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1874 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 151 = true))
    : ¬ (z 185 = true) ∨ (z 114 = true) ∨ ¬ (z 170 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 313 = true) ∨ (z 251 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 124 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit278 : (z 278 = true) := by
    simpa [neg22, neg3] using c2533
  have unit127 : (z 127 = true) := by
    simpa [neg27, neg19, neg0] using c628
  have unit128 : (z 128 = true) := by
    simpa [neg18, neg0, neg19] using c679
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg18, neg0] using c726
  have unit129 : (z 129 = true) := by
    simpa [unit128, neg0, unit127] using c674
  have unit126 : (z 126 = true) := by
    simpa [unit127, neg19, unit128] using c623
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg18] using c775
  have unit68 : (z 68 = true) := by
    simpa [neg17, neg8, unit126] using c520
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg27, neg8, unit127] using c572
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit127, neg8, neg27, neg17] using c3564
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c560
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c609
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit66, neg9, neg10] using c366
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit128] using c665
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit64, neg9] using c310
  have unit130 : (z 130 = true) := by
    simpa [unit72, unit129, unit128] using c721
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit64] using c259
  have unit131 : (z 131 = true) := by
    simpa [unit73, unit130, unit129] using c771
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, neg7] using c216
  have unit189 : (z 189 = true) := by
    simpa [neg26, unit187, unit131] using c827
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit247 : (z 247 = true) := by
    simpa [neg25, neg26, unit189] using c885
  have unit190 : (z 190 = true) := by
    simpa [unit189, neg16, unit188] using c882
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg15, unit134, unit190] using c980
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg15, unit247] using c984
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, neg6] using c64
  have unit250 : (z 250 = true) := by
    simpa [unit249, neg15] using c1033
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit113 : (z 113 = true) := by
    simpa [neg1, unit58] using c2809
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg14, unit250] using c1134
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg1, unit113, neg2] using c2766
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg24, unit113, neg5] using c2772
  have unit253 : (z 253 = true) := by
    simpa [unit252, neg14] using c1183
  have unit137 : (z 137 = true) := by
    simpa [unit79, unit136, unit135] using c1071
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit169, neg24, neg23] using c2729
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, neg2] using c2718
  have unit195 : (z 195 = true) := by
    simpa [neg14, unit193, unit137] using c1127
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit194, unit136] using c1124
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit137] using c1115
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit223 : (z 223 = true) := by
    simpa [neg4, unit225] using c2625
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit252, unit138, unit194] using c1180
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit195, unit137] using c1174
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit166 : (z 166 = true) := by
    simpa [neg4, unit168, unit110] using c2619
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit140 : (z 140 = true) := by
    simpa [unit82, unit139, unit138] using c1221
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit222 : (z 222 = true) := by
    simpa [neg3, neg4, unit166] using c2577
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg22, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, neg12, neg11] using c1294
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit197, unit83, unit139] using c1272
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg22, unit278] using c2487
  have unit314 : (z 314 = true) := by
    simpa [neg13, unit312] using c1391
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit141, unit197, unit198] using c1328
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit164] using c2466
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit221, unit107, unit165] using c2472
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit199, unit255, unit256] using c1386
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c2410
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c2359
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg21, neg20] using c2395
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, neg20] using c2346
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, neg13, unit314] using c1444
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit144 : (z 144 = true) := by
    simpa [unit200, unit142, unit86] using c1419
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit162, unit220, unit219] using c2379
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit200, unit144] using c1477
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit87, unit86] using c1460
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit161] using c2316
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit162, unit104] using c2319
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit89 : (z 89 = true) := by
    simpa [unit88, unit87] using c1509
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit103, unit104] using c2260
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit159 : (z 159 = true) := by
    simpa [unit103, unit160, unit161] using c2270
  have unit318 : (z 318 = true) := by
    simpa [unit344, unit316, unit260] using c1593
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit88, unit89, unit146] using c1565
  have unit158 : (z 158 = true) := by
    simpa [unit102, unit159, unit160] using c2220
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit103] using c2209
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit158] using c2166
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit215 : (z 215 = true) := by
    simpa [unit273, unit217, unit159] using c2227
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit345, unit261, unit317] using c1646
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit90, unit89] using c1610
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2110
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2059
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit206, unit148] using c1724
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit263, unit149, unit205] using c1730
  have unit92 : (z 92 = true) := by
    simpa [unit91, unit90] using c1659
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c1734
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit264, unit150, unit206] using c1780
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c1825
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit91, unit92, unit149] using c1715
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit212, unit98, unit156] using c2022
  have unit151 : (z 151 = true) := by
    simpa [unit93, unit150, unit149] using c1771
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  simpa [unit153, unit152, unit209, unit151] using c1874

theorem derive57_3619 (z : ℕ → Bool)
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c519 : (z 182 = true) ∨ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 68 = true))
    (c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true))
    (c571 : (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true))
    : (z 66 = true) ∨ (z 127 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 65 = true) ∨ (z 124 = true) ∨ (z 182 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg0, neg3] using c410
  have unit68 : (z 68 = true) := by
    simpa [unit67, neg0] using c459
  have unit126 : (z 126 = true) := by
    simpa [neg5, neg4, unit68] using c519
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, neg2] using c515
  simpa [unit69, neg1, unit126, neg2] using c571

theorem derive57_3620 (z : ℕ → Bool)
    (c3613 : ¬ (z 292 = true))
    (c3614 : (z 293 = true))
    (c3615 : (z 290 = true))
    (c3608 : ¬ (z 344 = true))
    (c3313 : ¬ (z 291 = true))
    (c3607 : ¬ (z 345 = true))
    (c3611 : ¬ (z 239 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3616 : ¬ (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c3553 : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c3554 : ¬ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 121 = true) ∨ (z 285 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c3555 : ¬ (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c3612 : ¬ (z 241 = true) ∨ (z 238 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c3045 : ¬ (z 184 = true) ∨ (z 180 = true) ∨ (z 238 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c3580 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true))
    (c3582 : ¬ (z 313 = true) ∨ (z 251 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 345 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c3617 : ¬ (z 123 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 124 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ (z 228 = true) ∨ ¬ (z 305 = true) ∨ (z 227 = true) ∨ (z 303 = true) ∨ ¬ (z 172 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 241 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c3326 : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c3571 : (z 170 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 120 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ (z 248 = true) ∨ (z 303 = true) ∨ ¬ (z 246 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 124 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 115 = true) ∨ (z 227 = true) ∨ ¬ (z 121 = true) ∨ (z 179 = true) ∨ (z 345 = true))
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c3618 : ¬ (z 185 = true) ∨ (z 114 = true) ∨ ¬ (z 170 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 311 = true) ∨ (z 310 = true) ∨ (z 313 = true) ∨ (z 251 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 124 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c3619 : (z 66 = true) ∨ (z 127 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 65 = true) ∨ (z 124 = true) ∨ (z 182 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    : ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg1, neg2] using c3611
  have unit237 : (z 237 = true) := by
    simpa [neg2, unit239] using c483
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, neg2] using c3616
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit233 : (z 233 = true) := by
    simpa [unit234] using c3546
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit177 : (z 177 = true) := by
    simpa [unit345, unit234] using c3553
  have unit178 : (z 178 = true) := by
    simpa [neg2, unit234, unit235] using c3499
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit234, unit178] using c281
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit345, unit231, unit289] using c146
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit345, unit234] using c3551
  have unit121 : (z 121 = true) := by
    simpa [unit179, unit178, unit177] using c329
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit229, unit172, unit173, unit176, unit121, unit285] using c3554
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit344, unit284, unit342] using c2796
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit229, unit172, unit173, unit174, unit121, unit177] using c3555
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit115 : (z 115 = true) := by
    simpa [unit228, unit172, unit173] using c24
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg2] using c3612
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg1] using c634
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit345, neg1, unit296] using c596
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit297, unit239, unit241] using c585
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, unit183, unit301, unit242] using c2915
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg2] using c435
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, neg0] using c576
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg0, unit180, neg2, unit183, unit242] using c3045
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg2, unit180, unit182] using c477
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit246, unit186, unit304, unit245] using c2942
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit308, unit307, unit248, unit303, unit246, unit245, unit186, unit241, neg0, unit183] using c3580
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit306, unit305, unit248, unit245, unit345] using c3582
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit306, unit248, unit246, unit124, unit186, neg0, unit334, unit335, unit279, unit115, unit281, unit282, unit228, unit305, unit227, unit303, unit172, unit245, unit183, unit175, unit176, unit177, unit179, unit178, unit241] using c3617
  have unit122 : (z 122 = true) := by
    simpa [unit123, unit124] using c417
  have unit65 : (z 65 = true) := by
    simpa [unit123, unit122, unit121] using c371
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit178, unit122] using c323
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, unit175] using c3325
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit176, unit120] using c223
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit175, unit119] using c173
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit171, unit282, unit226, unit227] using c3326
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit170 : (z 170 = true) := by
    simpa [unit280, unit224, unit171, unit117, unit118, unit116, unit119, unit122, unit120, unit306, unit305, unit248, unit303, unit246, unit245, unit186, unit241, neg0, unit183, unit124, unit334, unit335, unit279, unit226, unit115, unit227, unit121, unit179, unit345] using c3571
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit228, unit170, unit115] using c2822
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit114, unit170, unit280, unit224, unit171, unit116, unit119, unit125, unit65, unit122, unit311, unit310, unit313, unit251, unit248, unit246, unit124, unit186, neg0, unit333, unit334, unit279, unit226, unit227, unit303, unit245, unit183] using c3618
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit241, unit183, unit185] using c627
  have unit66 : (z 66 = true) := by
    simpa [unit127, unit125, unit65, unit124, unit182] using c3619
  have unit64 : (z 64 = true) := by
    simpa [unit65, unit122, unit66] using c365
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit121, unit65] using c315
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit120, unit64] using c265
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit119, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit118, unit62] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit117, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit116, unit60] using c63
  simpa [unit114, unit58, unit115, unit59] using c11

theorem derive57_3621 (z : ℕ → Bool)
    (c3614 : (z 293 = true))
    (c3613 : ¬ (z 292 = true))
    (c3313 : ¬ (z 291 = true))
    (c3615 : (z 290 = true))
    (c3607 : ¬ (z 345 = true))
    (c3608 : ¬ (z 344 = true))
    (c3612 : ¬ (z 241 = true) ∨ (z 238 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c3611 : ¬ (z 239 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c3616 : ¬ (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3553 : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c3554 : ¬ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 121 = true) ∨ (z 285 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c3555 : ¬ (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c3620 : ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ (z 238 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c422 : (z 180 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c316 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 63 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c3326 : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true))
    (c571 : (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c769 : (z 187 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 73 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2572 : (z 223 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true))
    (c3587 : (z 223 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 281 = true) ∨ (z 228 = true) ∨ (z 227 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1072 : (z 193 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2419 : (z 220 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 106 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true))
    (c1219 : (z 196 = true) ∨ (z 138 = true) ∨ (z 140 = true) ∨ ¬ (z 82 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1271 : (z 83 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1277 : (z 254 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 140 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true))
    (c1372 : (z 199 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1459 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2116 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 99 = true))
    (c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1478 : (z 144 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2060 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c1515 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 89 = true))
    (c1536 : (z 202 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1519 : (z 202 = true) ∨ (z 144 = true) ∨ (z 146 = true) ∨ ¬ (z 88 = true))
    (c2009 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1571 : (z 89 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1969 : (z 211 = true) ∨ (z 153 = true) ∨ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1966 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 96 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1910 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c1859 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c3585 : ¬ (z 208 = true) ∨ (z 156 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 266 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : ¬ (z 240 = true) ∨ (z 238 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg1] using c3612
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg0] using c634
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg0, neg1] using c3611
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit237 : (z 237 = true) := by
    simpa [neg1, unit239] using c483
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, neg1] using c3616
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg1] using c435
  have unit178 : (z 178 = true) := by
    simpa [neg1, unit234, unit235] using c3499
  have unit233 : (z 233 = true) := by
    simpa [unit234] using c3546
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit345, unit234] using c3551
  have unit177 : (z 177 = true) := by
    simpa [unit345, unit234] using c3553
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit234, unit178] using c281
  have unit121 : (z 121 = true) := by
    simpa [unit179, unit178, unit177] using c329
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit345, neg0, unit296] using c596
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit297, unit239, unit241] using c585
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit345, unit231, unit289] using c146
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, unit183, unit301, unit242] using c2915
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit229, unit172, unit173, unit176, unit121, unit285] using c3554
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit344, unit284, unit342] using c2796
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit229, unit172, unit173, unit174, unit121, unit177] using c3555
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit115 : (z 115 = true) := by
    simpa [unit228, unit172, unit173] using c24
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, neg1] using c3620
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit181, unit182] using c478
  have unit125 : (z 125 = true) := by
    simpa [unit183, unit182, unit181] using c529
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit181, unit125] using c473
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit182, unit124] using c524
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit123] using c368
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit179, unit121, unit123] using c372
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit178, unit122] using c323
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit180, unit122, unit124] using c422
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c409
  have unit64 : (z 64 = true) := by
    simpa [unit65, unit66] using c359
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, unit175] using c3325
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit124] using c465
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit65, unit64, unit121] using c316
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit176, unit120] using c223
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c510
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit63, unit64] using c260
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit171, unit282, unit226, unit227] using c3326
  have unit127 : (z 127 = true) := by
    simpa [unit69, unit126, unit125] using c571
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c559
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit184, unit70, unit126] using c622
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit127] using c615
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit128, unit184, unit185] using c678
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c660
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit131 : (z 131 = true) := by
    simpa [unit187, unit129, unit73] using c769
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit246, unit186, unit304, unit245] using c2942
  have unit189 : (z 189 = true) := by
    simpa [unit245, unit187, unit131] using c827
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit170 : (z 170 = true) := by
    simpa [unit114, unit171, unit115] using c2820
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit169 : (z 169 = true) := by
    simpa [unit113, unit170, unit171] using c2770
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit225 : (z 225 = true) := by
    simpa [unit283, unit227, unit169] using c2727
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit226, unit170] using c2723
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit167 : (z 167 = true) := by
    simpa [unit111, unit168, unit169] using c2670
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit166 : (z 166 = true) := by
    simpa [unit110, unit167, unit168] using c2620
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit110, unit109, unit166] using c2566
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit223, unit109, unit167] using c2572
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit79 : (z 79 = true) := by
    simpa [unit78, unit77] using c1009
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit223, unit166, unit222, unit279, unit115, unit281, unit228, unit227] using c3587
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c2510
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit223, unit222] using c2529
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit193, unit79, unit135] using c1072
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit78, unit79, unit136] using c1065
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit137, unit193, unit194] using c1128
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit80, unit79] using c1110
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit162 : (z 162 = true) := by
    simpa [unit220, unit164, unit106] using c2419
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit163] using c2416
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit193] using c3048
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1159
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit218, unit162] using c2323
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, unit139] using c1215
  have unit140 : (z 140 = true) := by
    simpa [unit196, unit138, unit82] using c1219
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit141 : (z 141 = true) := by
    simpa [unit83, unit140, unit139] using c1271
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit83, unit82] using c1260
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit196, unit140] using c1277
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit104, unit103, unit160] using c2266
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit273, unit159, unit217] using c2230
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit198, unit140] using c1324
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit255, unit141, unit197] using c1330
  have unit85 : (z 85 = true) := by
    simpa [unit84, unit83] using c1309
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit103] using c2210
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit199, unit255, unit256] using c1386
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit84, unit85, unit142] using c1365
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit199, unit85, unit141] using c1372
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2159
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit214, unit272, unit271] using c2137
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit86, unit85] using c1410
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit86] using c1459
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142] using c1418
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit157] using c2116
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit214, unit100, unit158] using c2122
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit144, unit200, unit201] using c1478
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2060
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit156, unit214, unit213] using c2079
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, unit145] using c1515
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit202, unit258, unit259] using c1536
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c1526
  have unit146 : (z 146 = true) := by
    simpa [unit202, unit144, unit88] using c1519
  have unit97 : (z 97 = true) := by
    simpa [unit98, unit99] using c2009
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit147 : (z 147 = true) := by
    simpa [unit89, unit146, unit145] using c1571
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c1584
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c1633
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c1575
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit153 : (z 153 = true) := by
    simpa [unit211, unit155, unit97] using c1969
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit154] using c1966
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit205 : (z 205 = true) := by
    simpa [unit261, unit203, unit147] using c1627
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit210, unit154] using c1923
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c1910
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c1859
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit156, unit210, unit211, unit266] using c3585
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit206, unit148] using c1724
  simpa [unit208, unit94, unit150, unit152] using c1822

theorem derive57_3622 (z : ℕ → Bool)
    (c3613 : ¬ (z 292 = true))
    (c3614 : (z 293 = true))
    (c3615 : (z 290 = true))
    (c3313 : ¬ (z 291 = true))
    (c3505 : (z 343 = true))
    (c3608 : ¬ (z 344 = true))
    (c3612 : ¬ (z 241 = true) ∨ (z 238 = true))
    (c3621 : ¬ (z 240 = true) ∨ (z 238 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c745 : (z 243 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    (c2447 : (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 335 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2394 : (z 276 = true) ∨ (z 332 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 334 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2340 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 274 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2147 : (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 329 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2094 : (z 270 = true) ∨ (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 328 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3575 : ¬ (z 319 = true) ∨ (z 331 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 344 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1589 : (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 261 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    : (z 238 = true) := by
  by_contra negated
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit241 : ¬ (z 241 = true) := by
    simpa [negated] using c3612
  have unit240 : ¬ (z 240 = true) := by
    simpa [negated] using c3621
  have unit239 : (z 239 = true) := by
    simpa [negated, unit240] using c533
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit236 : (z 236 = true) := by
    simpa [negated, unit239] using c3018
  have unit237 : ¬ (z 237 = true) := by
    simpa [negated, unit239] using c484
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit237, unit236, unit293] using c390
  have unit295 : (z 295 = true) := by
    simpa [unit237, unit294, unit293] using c445
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c334
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit343] using c3101
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c283
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit234, unit233, unit290] using c240
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c133
  have unit287 : (z 287 = true) := by
    simpa [unit231, unit288, unit289] using c144
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit241, unit299] using c3091
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, unit242, unit299] using c689
  have unit301 : (z 301 = true) := by
    simpa [unit243, unit300, unit299] using c745
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit229, unit230] using c30
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit302 : (z 302 = true) := by
    simpa [unit244, unit301, unit300] using c795
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit285, unit284, unit341] using c2790
  have unit340 : (z 340 = true) := by
    simpa [unit344, unit342, unit284] using c2793
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit302] using c839
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit250, unit251, unit308] using c1139
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit343, unit335] using c2447
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit332 : (z 332 = true) := by
    simpa [unit276, unit333, unit334] using c2394
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit276, unit275, unit332] using c2340
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : (z 313 = true) := by
    simpa [unit255, unit312, unit311] using c1345
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit328 : (z 328 = true) := by
    simpa [unit344, unit330, unit272] using c2193
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit273, unit272, unit329] using c2190
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit343, unit329] using c2147
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit256, unit257, unit314] using c1439
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit326 : (z 326 = true) := by
    simpa [unit270, unit327, unit328] using c2094
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit331, unit268, unit269, unit273, unit272, unit344] using c3575
  have unit318 : (z 318 = true) := by
    simpa [unit344, unit316, unit260] using c1593
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit259, unit260, unit317] using c1589
  simpa [unit261, unit319, unit318, unit317] using c1645

theorem derive57_3623 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3622 : (z 238 = true))
    (c3614 : (z 293 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    : ¬ (z 237 = true) ∨ ¬ (z 179 = true) ∨ (z 180 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg1, unit345] using c3551
  have unit236 : (z 236 = true) := by
    simpa [neg2, neg0, unit238] using c436
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit293, neg0] using c389
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg2, neg1, unit236] using c382
  simpa [unit178, unit234, unit235, unit236] using c336

theorem derive57_3624 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    : (z 239 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, unit238] using c534
  simpa [unit240, neg0, neg1] using c583

theorem derive57_3625 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c3623 : ¬ (z 237 = true) ∨ ¬ (z 179 = true) ∨ (z 180 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    : ¬ (z 239 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg1, neg2, neg0] using c532
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, neg0] using c486
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, neg2] using c476
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit237, unit180] using c3623
  simpa [unit180, unit179, unit181] using c425

theorem derive57_3626 (z : ℕ → Bool)
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c3625 : ¬ (z 239 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true))
    : (z 183 = true) ∨ (z 184 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit182 : (z 182 = true) := by
    simpa [neg0, neg1] using c575
  simpa [neg2, neg0, unit182] using c3625

theorem derive57_3627 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c3505 : (z 343 = true))
    (c3614 : (z 293 = true))
    (c3626 : (z 183 = true) ∨ (z 184 = true) ∨ ¬ (z 239 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    : ¬ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit183 : (z 183 = true) := by
    simpa [neg1, neg2] using c3626
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg1, unit183, neg0] using c582
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg2, unit183] using c531
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit240, neg2, unit238] using c540
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit343] using c3101
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c491
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, unit181, neg2] using c488
  simpa [unit237, unit295, unit294, unit293] using c445

theorem derive57_3628 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c3614 : (z 293 = true))
    (c3607 : ¬ (z 345 = true))
    (c3608 : ¬ (z 344 = true))
    (c3624 : (z 239 = true) ∨ (z 241 = true))
    (c3626 : (z 183 = true) ∨ (z 184 = true) ∨ ¬ (z 239 = true))
    (c3627 : ¬ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 239 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    : (z 184 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit239 : (z 239 = true) := by
    simpa [neg1] using c3624
  have unit183 : (z 183 = true) := by
    simpa [neg0, unit239] using c3626
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg0, unit239] using c3627
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c526
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, unit238] using c537
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, unit239] using c486
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg1, unit240, unit239] using c590
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  simpa [unit344, unit295, unit297, unit239] using c543

theorem derive57_3630 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3614 : (z 293 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    : (z 296 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg0, unit343] using c3101
  have unit294 : (z 294 = true) := by
    simpa [unit295, neg0] using c491
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, neg1, neg2] using c488
  simpa [unit237, unit295, unit294, unit293] using c445

theorem derive57_3631 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3614 : (z 293 = true))
    (c3622 : (z 238 = true))
    (c489 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    : ¬ (z 295 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit237 : (z 237 = true) := by
    simpa [unit238, neg0, neg1] using c489
  simpa [unit345, unit237, unit293, neg0] using c446

theorem derive57_3632 (z : ℕ → Bool)
    (c3608 : ¬ (z 344 = true))
    (c3622 : (z 238 = true))
    (c3624 : (z 239 = true) ∨ (z 241 = true))
    (c3628 : (z 184 = true) ∨ (z 241 = true))
    (c3631 : ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c3630 : (z 296 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 239 = true))
    : (z 241 = true) := by
  by_contra negated
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit239 : (z 239 = true) := by
    simpa [negated] using c3624
  have unit184 : (z 184 = true) := by
    simpa [negated] using c3628
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239] using c3631
  have unit297 : (z 297 = true) := by
    simpa [unit344, unit295, unit239] using c543
  have unit240 : ¬ (z 240 = true) := by
    simpa [negated, unit297, unit239] using c590
  have unit182 : (z 182 = true) := by
    simpa [unit240, unit239, unit238] using c537
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit240, unit239, unit238] using c540
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit184] using c576
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit239, unit183] using c531
  simpa [unit296, unit181, unit239] using c3630

theorem derive57_3633 (z : ℕ → Bool)
    (c3614 : (z 293 = true))
    (c3313 : ¬ (z 291 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c3507 : ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true))
    : ¬ (z 236 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ ¬ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit235 : (z 235 = true) := by
    simpa [neg0, unit293, neg3] using c389
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, neg1, unit235] using c288
  have unit234 : (z 234 = true) := by
    simpa [neg2, unit235, neg0] using c336
  simpa [neg1, unit233, unit234] using c3507

theorem derive57_3634 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3615 : (z 290 = true))
    (c3608 : ¬ (z 344 = true))
    (c3313 : ¬ (z 291 = true))
    (c3633 : ¬ (z 236 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ ¬ (z 237 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c3315 : (z 176 = true) ∨ (z 178 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    : ¬ (z 177 = true) ∨ (z 178 = true) ∨ ¬ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, neg1, neg2] using c3633
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, neg2] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit233 : (z 233 = true) := by
    simpa [unit291, unit235, neg0] using c285
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg1, neg0, unit234] using c282
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit345, unit231, unit289] using c146
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit285 : (z 285 = true) := by
    simpa [unit176, neg1, unit230, unit231] using c3315
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  simpa [unit345, unit341, unit286, unit285] using c2843

theorem derive57_3635 (z : ℕ → Bool)
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c3634 : ¬ (z 177 = true) ∨ (z 178 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 180 = true) ∨ (z 181 = true) ∨ ¬ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg1, neg0, neg2] using c432
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, neg0] using c376
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  simpa [unit177, unit178, neg2] using c3634

theorem derive57_3636 (z : ℕ → Bool)
    (c3635 : ¬ (z 180 = true) ∨ (z 181 = true) ∨ ¬ (z 237 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c3623 : ¬ (z 237 = true) ∨ ¬ (z 179 = true) ∨ (z 180 = true))
    : (z 181 = true) ∨ ¬ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, neg1] using c3635
  have unit179 : (z 179 = true) := by
    simpa [unit180, neg0] using c425
  simpa [neg1, unit179, unit180] using c3623

theorem derive57_3637 (z : ℕ → Bool)
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3636 : (z 181 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg1, neg0, neg2] using c488
  simpa [unit181, neg0] using c3636

theorem derive57_3638 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c3607 : ¬ (z 345 = true))
    (c3631 : ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c3637 : ¬ (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 239 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3440 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 178 = true))
    (c3553 : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    : (z 180 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg1] using c3631
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, neg1] using c3637
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c434
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit181 : (z 181 = true) := by
    simpa [unit237, unit238, neg1] using c486
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, unit181] using c426
  have unit178 : (z 178 = true) := by
    simpa [unit179, neg0] using c375
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit179, unit178, unit235] using c332
  have unit234 : (z 234 = true) := by
    simpa [unit236, unit235, unit178] using c3440
  simpa [unit177, unit345, unit234] using c3553

theorem derive57_3639 (z : ℕ → Bool)
    (c3622 : (z 238 = true))
    (c3313 : ¬ (z 291 = true))
    (c3615 : (z 290 = true))
    (c3638 : (z 180 = true) ∨ ¬ (z 239 = true))
    (c3631 : ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c3637 : ¬ (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 239 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    : (z 179 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit180 : (z 180 = true) := by
    simpa [neg1] using c3638
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg1] using c3631
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, neg1] using c3637
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c434
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg0, unit180] using c376
  have unit177 : (z 177 = true) := by
    simpa [unit178, neg0] using c325
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit178, unit236, unit235] using c337
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, unit177, unit235] using c288
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c233
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit232, unit233] using c3443
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit176, unit177] using c226
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit288, unit230, unit232] using c138
  simpa [unit175, unit174, unit176] using c175

theorem derive57_3640 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3622 : (z 238 = true))
    (c3637 : ¬ (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 239 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3639 : (z 179 = true) ∨ ¬ (z 239 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c3440 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 178 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    : (z 295 = true) ∨ ¬ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg0, neg1] using c3637
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c434
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit179 : (z 179 = true) := by
    simpa [neg1] using c3639
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit179, unit345] using c3551
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit236] using c3316
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit234, unit236, unit235] using c3440
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c233
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit232, unit233] using c3443
  simpa [unit177, unit176, unit178] using c275

theorem derive57_3641 (z : ℕ → Bool)
    (c3631 : ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c3640 : (z 295 = true) ∨ ¬ (z 239 = true))
    : ¬ (z 239 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit295 : ¬ (z 295 = true) := by
    simpa [negated] using c3631
  simpa [unit295, negated] using c3640

theorem derive57_3642 (z : ℕ → Bool)
    (c3641 : ¬ (z 239 = true))
    (c3622 : (z 238 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    : ¬ (z 240 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit239 : ¬ (z 239 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3641
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  simpa [unit239, unit238, negated] using c534

theorem derive57_3643 (z : ℕ → Bool)
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    : (z 233 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit232 : (z 232 = true) := by
    simpa [neg0, neg2] using c233
  simpa [unit232, neg1, neg0] using c3443

theorem derive57_3644 (z : ℕ → Bool)
    (c3614 : (z 293 = true))
    (c3622 : (z 238 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 233 = true) ∨ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, neg0] using c284
  have unit236 : (z 236 = true) := by
    simpa [neg1, neg0] using c3316
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit238] using c434
  simpa [unit235, unit236, unit293, unit237] using c389

theorem derive57_3645 (z : ℕ → Bool)
    (c3607 : ¬ (z 345 = true))
    (c3615 : (z 290 = true))
    (c3551 : ¬ (z 179 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    (c3644 : ¬ (z 233 = true) ∨ (z 234 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c3643 : (z 233 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    : ¬ (z 179 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit234 : ¬ (z 234 = true) := by
    simpa [negated, unit345] using c3551
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234] using c3644
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c233
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit233, unit234] using c3643
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit288, unit230, unit232] using c138
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c175
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c226
  have unit178 : (z 178 = true) := by
    simpa [unit176, unit175] using c3240
  simpa [unit177, unit178, unit235, negated] using c331

theorem derive57_3646 (z : ℕ → Bool)
    (c3615 : (z 290 = true))
    (c3645 : ¬ (z 179 = true))
    (c3622 : (z 238 = true))
    (c3613 : ¬ (z 292 = true))
    (c3614 : (z 293 = true))
    (c3642 : ¬ (z 240 = true))
    (c3632 : (z 241 = true))
    (c3607 : ¬ (z 345 = true))
    (c3505 : (z 343 = true))
    (c3608 : ¬ (z 344 = true))
    (c3644 : ¬ (z 233 = true) ∨ (z 234 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c3643 : (z 233 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c3440 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 178 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2684 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2585 : (z 337 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 223 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2543 : (z 345 = true) ∨ (z 335 = true) ∨ (z 337 = true) ∨ ¬ (z 279 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c3103 : ¬ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 343 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c1143 : (z 344 = true) ∨ (z 307 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true))
    (c3030 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1196 : (z 345 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2147 : (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 329 = true))
    (c3265 : ¬ (z 271 = true) ∨ (z 270 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c1982 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1548 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 315 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    : (z 234 = true) := by
  by_contra negated
  have unit290 : (z 290 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3615
  have unit179 : ¬ (z 179 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3645
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3613
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3614
  have unit240 : ¬ (z 240 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3642
  have unit241 : (z 241 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3632
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit344 : ¬ (z 344 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3608
  have unit233 : ¬ (z 233 = true) := by
    simpa [negated] using c3644
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit235 : (z 235 = true) := by
    simpa [negated, unit233] using c283
  have unit232 : (z 232 = true) := by
    simpa [unit233, negated] using c233
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit233, negated] using c3643
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit343, unit287] using c43
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit288, unit230, unit232] using c138
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit232] using c134
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c175
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c126
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit178 : (z 178 = true) := by
    simpa [unit176, unit175] using c3240
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit181 : (z 181 = true) := by
    simpa [unit179, unit178] using c3218
  have unit236 : (z 236 = true) := by
    simpa [negated, unit235, unit178] using c3440
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, unit229] using c28
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit342, unit229] using c2839
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit238] using c481
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit238] using c434
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit283 : (z 283 = true) := by
    simpa [unit227, unit284, unit285] using c2786
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit240, unit296, unit297] using c594
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c2684
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit279 : (z 279 = true) := by
    simpa [unit337, unit281, unit223] using c2585
  have unit243 : (z 243 = true) := by
    simpa [unit185, unit242, unit241] using c687
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit335 : (z 335 = true) := by
    simpa [unit345, unit337, unit279] using c2543
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit344, unit278, unit336] using c2496
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit343] using c3103
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit247 : (z 247 = true) := by
    simpa [unit189, unit246, unit245] using c887
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, unit247] using c931
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit334, unit220, unit278] using c2438
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit189] using c2958
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit218, unit217, unit274] using c2282
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit251 : (z 251 = true) := by
    simpa [unit307, unit249, unit193] using c1085
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c2175
  have unit309 : (z 309 = true) := by
    simpa [unit344, unit307, unit251] using c1143
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit308, unit248] using c3030
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit328 : (z 328 = true) := by
    simpa [unit344, unit330, unit272] using c2193
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit271] using c2132
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit345, unit252, unit308] using c1196
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit343, unit329] using c2147
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit273] using c3265
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, unit196, unit252] using c1238
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit268 : (z 268 = true) := by
    simpa [unit212, unit269, unit270] using c2036
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit268] using c1982
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, unit256] using c1381
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : (z 258 = true) := by
    simpa [unit200, unit257, unit256] using c1437
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit209, unit208, unit265] using c1832
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c1776
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit266, unit208] using c1835
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit343, unit315] using c1548
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit207] using c1725
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit321, unit265] using c1789
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  simpa [unit319, unit205, unit261, unit263] using c1688

theorem derive57_3647 (z : ℕ → Bool)
    (c3646 : (z 234 = true))
    (c3546 : (z 233 = true) ∨ ¬ (z 234 = true))
    : (z 233 = true) := by
  by_contra negated
  have unit234 : (z 234 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3646
  simpa [negated, unit234] using c3546

theorem derive57_3648 (z : ℕ → Bool)
    (c3646 : (z 234 = true))
    (c3607 : ¬ (z 345 = true))
    (c3553 : (z 177 = true) ∨ (z 345 = true) ∨ ¬ (z 234 = true))
    : (z 177 = true) := by
  by_contra negated
  have unit234 : (z 234 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3646
  have unit345 : ¬ (z 345 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3607
  simpa [negated, unit345, unit234] using c3553

theorem derive57_3652 (z : ℕ → Bool)
    (c3648 : (z 177 = true))
    (c3647 : (z 233 = true))
    (c3313 : ¬ (z 291 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    : ¬ (z 235 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit177 : (z 177 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3648
  have unit233 : (z 233 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3647
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  simpa [unit291, unit177, unit233, negated] using c288

theorem derive57_3657 (z : ℕ → Bool)
    (c3652 : ¬ (z 235 = true))
    (c3646 : (z 234 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    : ¬ (z 236 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit235 : ¬ (z 235 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3652
  have unit234 : (z 234 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3646
  simpa [unit235, unit234, negated] using c334

theorem derive57_3658 (z : ℕ → Bool)
    (c3652 : ¬ (z 235 = true))
    (c3646 : (z 234 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    : (z 237 = true) := by
  by_contra negated
  have unit235 : ¬ (z 235 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3652
  have unit234 : (z 234 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3646
  simpa [unit235, negated, unit234] using c3216

theorem derive57_3662 (z : ℕ → Bool)
    (c3657 : ¬ (z 236 = true))
    (c3622 : (z 238 = true))
    (c3658 : (z 237 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    : (z 180 = true) := by
  by_contra negated
  have unit236 : ¬ (z 236 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3657
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  have unit237 : (z 237 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3658
  simpa [negated, unit236, unit237, unit238] using c436

theorem derive57_3664 (z : ℕ → Bool)
    (c3658 : (z 237 = true))
    (c3641 : ¬ (z 239 = true))
    (c3622 : (z 238 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    : (z 181 = true) := by
  by_contra negated
  have unit237 : (z 237 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3658
  have unit239 : ¬ (z 239 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3641
  have unit238 : (z 238 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3622
  simpa [negated, unit239, unit238, unit237] using c487

theorem derive57_3665 (z : ℕ → Bool)
    (c3658 : (z 237 = true))
    (c3664 : (z 181 = true))
    (c3645 : ¬ (z 179 = true))
    (c3662 : (z 180 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    : False := by
  have unit237 : (z 237 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3658
  have unit181 : (z 181 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3664
  have unit179 : ¬ (z 179 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3645
  have unit180 : (z 180 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3662
  simpa [unit179, unit180, unit237, unit181] using c431
