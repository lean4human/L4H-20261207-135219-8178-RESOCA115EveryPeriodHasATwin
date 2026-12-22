import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3363 (z : ℕ → Bool)
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2883 : ¬ (z 212 = true) ∨ (z 160 = true) ∨ ¬ (z 214 = true) ∨ (z 270 = true) ∨ (z 215 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    : ¬ (z 214 = true) ∨ (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg5, neg0] using c2176
  have unit160 : (z 160 = true) := by
    simpa [neg3, neg0, neg4, neg5] using c2883
  simpa [neg2, unit216, neg1, unit160] using c2277

theorem derive57_3364 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c3362 : ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ (z 326 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 330 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2094 : (z 270 = true) ∨ (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 328 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c3334 : (z 273 = true) ∨ ¬ (z 275 = true) ∨ (z 329 = true) ∨ ¬ (z 212 = true) ∨ (z 218 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 219 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c3363 : ¬ (z 214 = true) ∨ (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 212 = true) ∨ (z 270 = true) ∨ (z 215 = true))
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
    : (z 325 = true) ∨ (z 326 = true) ∨ (z 323 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 330 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit278 : (z 278 = true) := by
    simpa [neg17, neg15] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg9, neg12] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg17, unit278] using c2487
  have unit275 : (z 275 = true) := by
    simpa [neg8, unit277] using c2383
  have unit327 : (z 327 = true) := by
    simpa [neg1, neg0] using c2041
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg18, neg2, neg0] using c1943
  have unit211 : (z 211 = true) := by
    simpa [unit267, neg4, neg3] using c1986
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit327, neg1, neg3, neg6, neg18, neg19] using c3362
  have unit212 : (z 212 = true) := by
    simpa [unit270, neg3, neg4] using c2037
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, neg3] using c2084
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit270, neg1, unit327] using c2094
  have unit213 : (z 213 = true) := by
    simpa [unit212, neg3, unit211] using c2032
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c2133
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg5, unit271, unit272] using c2186
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit328, unit327] using c2142
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c2234
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg7, unit274, neg8] using c2335
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit273, unit275, unit329, unit212, unit218, unit271, unit272, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c3334
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit277, unit219, unit221] using c2427
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit218, unit274, unit212, unit270, neg5] using c3363
  have unit216 : (z 216 = true) := by
    simpa [neg5, unit214] using c2175
  have unit156 : (z 156 = true) := by
    simpa [unit214, unit213, unit212] using c2079
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit159 : (z 159 = true) := by
    simpa [neg5, unit216, unit217] using c2228
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit217, unit159] using c2274
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c2118
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit214, unit156, unit158] using c2122
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg5, unit157, unit159] using c2172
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
    simpa [unit163, unit162] using c2418
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit162] using c2365
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg9, unit164, neg10] using c2519
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c2410
  simpa [unit107, unit106, unit108] using c2459

theorem derive57_3365 (z : ℕ → Bool)
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    : ¬ (z 273 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit274 : (z 274 = true) := by
    simpa [neg0, neg2] using c2284
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg3, neg0, neg2] using c2288
  have unit218 : (z 218 = true) := by
    simpa [neg4, neg2, unit274] using c2337
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  simpa [unit216, neg1, unit217] using c2225

theorem derive57_3366 (z : ℕ → Bool)
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg2, neg3] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg2] using c2475
  have unit219 : (z 219 = true) := by
    simpa [neg0, unit220] using c2376
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg1, neg0, unit220] using c2380
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, unit219] using c2429
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit220] using c2423
  simpa [unit164, neg3, unit163, neg4, neg2, neg5] using c2890

theorem derive57_3368 (z : ℕ → Bool)
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c3352 : (z 265 = true) ∨ (z 264 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 319 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1723 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 150 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1673 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 149 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg6, neg3, neg7] using c1885
  have unit207 : (z 207 = true) := by
    simpa [neg2, unit209] using c1825
  have unit263 : (z 263 = true) := by
    simpa [neg4, neg3] using c1783
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg3, neg4, neg6, neg7, neg0, neg9] using c3352
  have unit206 : (z 206 = true) := by
    simpa [neg4, unit263, neg0] using c1737
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg9, neg5] using c1645
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, neg0] using c1634
  have unit205 : (z 205 = true) := by
    simpa [unit261, neg0, unit263] using c1686
  have unit204 : (z 204 = true) := by
    simpa [unit205, neg0, unit206] using c1681
  have unit150 : (z 150 = true) := by
    simpa [neg2, unit207, unit206] using c1779
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, neg5] using c1592
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit207, neg1] using c1773
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit206, unit150] using c1723
  have unit258 : (z 258 = true) := by
    simpa [unit316, unit315, neg8] using c1495
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit205, unit149] using c1673
  have unit202 : (z 202 = true) := by
    simpa [unit260, unit259, unit258] using c1537
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit204, unit148] using c1623
  simpa [unit260, unit146, unit202, unit204] using c1580

theorem derive57_3370 (z : ℕ → Bool)
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1447 : (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 315 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    : (z 262 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit318 : (z 318 = true) := by
    simpa [neg7, neg4] using c1691
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg4, neg0, neg3] using c1735
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg2] using c1684
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, neg1] using c1726
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg7, unit318] using c1645
  have unit260 : (z 260 = true) := by
    simpa [unit261, neg0] using c1633
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit313 : (z 313 = true) := by
    simpa [neg5, neg8, unit315] using c1447
  have unit258 : (z 258 = true) := by
    simpa [unit316, unit315, neg5] using c1495
  have unit256 : (z 256 = true) := by
    simpa [neg6, unit313, neg5] using c1394
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit258] using c1434
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit316, unit258, unit260] using c1538
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit260, unit259] using c1587
  simpa [unit202, unit203, unit260, unit204] using c1581

theorem derive57_3371 (z : ℕ → Bool)
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c3370 : (z 262 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c3368 : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : (z 265 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit318 : (z 318 = true) := by
    simpa [neg9, neg2] using c1691
  have unit263 : (z 263 = true) := by
    simpa [neg1, neg0] using c1783
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg5, neg0, neg6] using c1885
  have unit153 : ¬ (z 153 = true) := by
    simpa [neg6, unit209, neg4] using c1927
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, neg3] using c1876
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit262 : (z 262 = true) := by
    simpa [unit207, unit263, neg1, neg2, neg7, neg8, neg9, neg10] using c3370
  have unit206 : (z 206 = true) := by
    simpa [neg1, unit263, unit262] using c1737
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit262, unit208, neg0, neg1, unit318, neg5, neg6, neg7, neg9] using c3368
  have unit150 : (z 150 = true) := by
    simpa [unit208, unit207, unit206] using c1779
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit153] using c1867
  simpa [unit151, unit150, unit152] using c1818

theorem derive57_3373 (z : ℕ → Bool)
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c2077 : (z 270 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1972 : (z 211 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2021 : (z 98 = true) ∨ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1866 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 94 = true))
    (c1810 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c1759 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1722 : (z 206 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    : (z 157 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 270 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit213 : (z 213 = true) := by
    simpa [neg10, neg1] using c2025
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg0, neg13, unit213] using c2129
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg12, neg10, unit214] using c2077
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg0] using c2067
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg1, neg2, unit155] using c1972
  have unit154 : (z 154 = true) := by
    simpa [neg2, unit155] using c1968
  have unit98 : (z 98 = true) := by
    simpa [unit156, unit155, unit154] using c2021
  have unit152 : (z 152 = true) := by
    simpa [neg2, neg6, unit154] using c1923
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c1960
  have unit151 : (z 151 = true) := by
    simpa [unit152, neg8, neg2] using c1873
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c1909
  have unit150 : (z 150 = true) := by
    simpa [unit151, neg9, unit152] using c1823
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit152] using c1866
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c1810
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg11, unit150, neg9] using c1780
  have unit149 : (z 149 = true) := by
    simpa [unit150, neg7, unit151] using c1773
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c1759
  have unit204 : (z 204 = true) := by
    simpa [neg4, unit206] using c1675
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit206, unit92, unit150] using c1722
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg5, neg3, unit204] using c1580
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c1668
  simpa [unit147, unit146, unit148] using c1617

theorem derive57_3374 (z : ℕ → Bool)
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    : ¬ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit151 : (z 151 = true) := by
    simpa [neg0, neg6, neg1] using c1873
  have unit150 : (z 150 = true) := by
    simpa [unit151, neg7, neg0] using c1823
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg8, unit150, neg7] using c1780
  have unit149 : (z 149 = true) := by
    simpa [unit150, neg5, unit151] using c1773
  have unit204 : (z 204 = true) := by
    simpa [neg3, unit206] using c1675
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg4, neg2, unit204] using c1580
  have unit203 : (z 203 = true) := by
    simpa [neg2, unit204] using c1576
  have unit147 : (z 147 = true) := by
    simpa [neg3, unit204, unit203] using c1629
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit149] using c1668
  simpa [unit146, unit147, unit204, unit148] using c1623

theorem derive57_3375 (z : ℕ → Bool)
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3373 : (z 157 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 270 = true) ∨ (z 215 = true))
    (c3374 : ¬ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 264 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    : ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 212 = true) ∨ (z 267 = true) ∨ (z 264 = true) ∨ (z 270 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg9, neg0, neg6] using c1930
  have unit213 : (z 213 = true) := by
    simpa [neg8, unit211] using c2025
  have unit157 : (z 157 = true) := by
    simpa [unit211, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg10, neg11, neg12] using c3373
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg5, neg6, neg7, neg10] using c3374
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit152, neg0, neg4] using c1923
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, neg0] using c1968
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c2017
  simpa [unit155, unit156, unit213, unit157] using c2073

theorem derive57_3376 (z : ℕ → Bool)
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1685 : (z 319 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c3375 : ¬ (z 153 = true) ∨ ¬ (z 202 = true) ∨ (z 205 = true) ∨ (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 212 = true) ∨ (z 267 = true) ∨ (z 264 = true) ∨ (z 270 = true) ∨ (z 215 = true))
    (c1929 : (z 153 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c2127 : (z 271 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 157 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    : ¬ (z 265 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit321 : (z 321 = true) := by
    simpa [neg4, neg11] using c1741
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg3, neg4, unit321] using c1794
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, unit321] using c1842
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg12, unit323, neg7] using c1943
  have unit318 : (z 318 = true) := by
    simpa [neg11, neg4] using c1691
  have unit208 : (z 208 = true) := by
    simpa [neg3, neg0, neg1] using c1836
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg3, neg0] using c1784
  have unit209 : (z 209 = true) := by
    simpa [unit267, neg1, neg0] using c1887
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0, unit209] using c1831
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg1, unit208] using c1882
  have unit262 : (z 262 = true) := by
    simpa [unit263, neg3] using c1733
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg2, neg6, neg7, neg8, neg9, unit262, neg4, neg10, neg11, neg12] using c3353
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg11, unit318] using c1645
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c1634
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg11, unit261, unit263] using c1685
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit258 : (z 258 = true) := by
    simpa [unit316, unit315, neg5] using c1495
  have unit202 : (z 202 = true) := by
    simpa [unit260, unit259, unit258] using c1537
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit202, unit205, unit260, unit210, unit207, unit209, unit208, neg2, unit267, neg3, neg8, neg10] using c3375
  have unit211 : (z 211 = true) := by
    simpa [unit153, unit210, unit209] using c1929
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg2, unit211] using c2026
  have unit154 : (z 154 = true) := by
    simpa [neg2, unit211, unit210] using c1979
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg9, unit213, neg10] using c2127
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit153, unit154, unit211] using c1973
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c2018
  simpa [unit156, unit155, unit157] using c2067

theorem derive57_3377 (z : ℕ → Bool)
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c3371 : (z 265 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 210 = true) ∨ (z 211 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c3370 : (z 262 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c3368 : ¬ (z 262 = true) ∨ ¬ (z 151 = true) ∨ (z 208 = true) ∨ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 318 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 314 = true) ∨ (z 319 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 212 = true) ∨ (z 267 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit321 : (z 321 = true) := by
    simpa [neg5, neg8] using c1741
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg4, neg5, unit321] using c1794
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, unit321] using c1842
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, neg1, neg3] using c1885
  have unit263 : (z 263 = true) := by
    simpa [neg4, neg1] using c1783
  have unit318 : (z 318 = true) := by
    simpa [neg8, neg5] using c1691
  have unit211 : (z 211 = true) := by
    simpa [neg1, neg4, neg5, neg0, unit323, neg3, neg6, neg7, neg8, neg9] using c3371
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, neg0] using c1876
  have unit154 : (z 154 = true) := by
    simpa [neg2, unit211, neg0] using c1979
  have unit153 : (z 153 = true) := by
    simpa [unit209, neg0, unit211] using c1928
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit152 : (z 152 = true) := by
    simpa [unit153, neg0, unit154] using c1923
  have unit262 : (z 262 = true) := by
    simpa [unit207, unit263, neg4, neg5, neg6, neg7, neg8, neg9] using c3370
  have unit206 : (z 206 = true) := by
    simpa [neg4, unit263, unit262] using c1737
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit262, unit208, neg1, neg4, unit318, unit323, neg3, neg6, neg8] using c3368
  have unit150 : (z 150 = true) := by
    simpa [unit208, unit207, unit206] using c1779
  simpa [unit151, unit150, unit152] using c1818

theorem derive57_3378 (z : ℕ → Bool)
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    : ¬ (z 206 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 264 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg4, neg0, neg2] using c1780
  have unit207 : (z 207 = true) := by
    simpa [neg0, neg2] using c1776
  have unit151 : (z 151 = true) := by
    simpa [neg3, neg2, unit207] using c1829
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit150, unit151, neg2] using c1823
  simpa [unit152, unit151, neg1] using c1868

theorem derive57_3379 (z : ℕ → Bool)
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c3370 : (z 262 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1447 : (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 315 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    : (z 206 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit318 : (z 318 = true) := by
    simpa [neg6, neg3] using c1691
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg0, neg2, neg1] using c1737
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, neg1] using c1684
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit262, neg1, neg2, neg3, neg4, neg5, neg6, neg7] using c3370
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit261, neg6, unit318] using c1645
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c1633
  have unit205 : (z 205 = true) := by
    simpa [neg0, unit207] using c1725
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit317, unit318] using c1592
  have unit315 : (z 315 = true) := by
    simpa [unit316, unit317] using c1541
  have unit313 : (z 313 = true) := by
    simpa [neg4, neg7, unit315] using c1447
  have unit258 : (z 258 = true) := by
    simpa [unit316, unit315, neg4] using c1495
  have unit256 : (z 256 = true) := by
    simpa [neg5, unit313, neg4] using c1394
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit258] using c1434
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit316, unit258, unit260] using c1538
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit260, unit259] using c1587
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit260] using c1581
  simpa [unit204, unit203, unit205] using c1626

theorem derive57_3380 (z : ℕ → Bool)
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c3364 : (z 325 = true) ∨ (z 326 = true) ∨ (z 323 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 330 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c3376 : ¬ (z 265 = true) ∨ ¬ (z 266 = true) ∨ (z 212 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c3377 : ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 212 = true) ∨ (z 267 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c3379 : (z 206 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c3378 : ¬ (z 206 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 208 = true) ∨ (z 209 = true) ∨ (z 264 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 325 = true) ∨ (z 326 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit321 : (z 321 = true) := by
    simpa [neg1, neg9] using c1741
  have unit324 : (z 324 = true) := by
    simpa [neg4, neg5] using c1991
  have unit269 : (z 269 = true) := by
    simpa [neg6, neg7] using c2083
  have unit344 : (z 344 = true) := by
    simpa [neg23, neg22] using c45
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg0, neg1, unit321] using c1794
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, unit321] using c1842
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg4, neg5, unit323, unit269, neg8, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23] using c3364
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg22, unit323, neg4] using c1943
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg5, unit268, neg6] using c2035
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit212, neg0, neg1, neg2, unit324, neg4, neg6, neg7, neg8, neg9, neg22] using c3376
  have unit263 : (z 263 = true) := by
    simpa [neg0, unit265] using c1783
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, unit265, unit267] using c1885
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit265, unit212, unit267, neg0, neg1, neg2, neg3, neg9, unit344] using c3377
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit268, unit210, unit212] using c1977
  have unit206 : (z 206 = true) := by
    simpa [unit263, neg0, neg1, neg2, neg3, neg9, unit344] using c3379
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg0, unit206, unit208] using c1780
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c1776
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit206, unit208, unit209, neg0] using c3378
  have unit151 : (z 151 = true) := by
    simpa [unit209, unit208, unit207] using c1829
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  simpa [unit150, unit151, unit208, unit152] using c1823

theorem derive57_3381 (z : ℕ → Bool)
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c3357 : (z 314 = true) ∨ (z 312 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c3365 : ¬ (z 273 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c3346 : ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 343 = true))
    (c3380 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 314 = true) ∨ (z 312 = true) ∨ (z 325 = true) ∨ (z 326 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3359 : (z 320 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    : (z 320 = true) ∨ (z 312 = true) ∨ (z 331 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit330 : (z 330 = true) := by
    simpa [neg2, neg3] using c2291
  have unit314 : (z 314 = true) := by
    simpa [neg1, unit330, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c3357
  have unit278 : (z 278 = true) := by
    simpa [neg13, neg11] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg5, neg8] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg13, unit278] using c2487
  have unit275 : (z 275 = true) := by
    simpa [neg4, unit277] using c2383
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg2, neg4, unit277, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c3349
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit215, unit275, neg2, neg4] using c3365
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg2, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg4, neg5, neg8, neg9, neg11] using c3366
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg4, unit275] using c2337
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit330, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg15] using c3346
  have unit264 : (z 264 = true) := by
    simpa [neg0, unit314, neg1, unit325, unit326, unit270, unit271, unit215, unit319, unit330, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c3380
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, unit264, unit269, unit215, unit319, unit275, neg2, neg4, neg14, neg15] using c3359
  have unit322 : (z 322 = true) := by
    simpa [neg14, neg0, unit264] using c1793
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit323 : (z 323 = true) := by
    simpa [unit322, unit324] using c1892
  simpa [unit267, unit325, unit324, unit323] using c1945

theorem derive57_3382 (z : ℕ → Bool)
    (c1747 : (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 321 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1897 : (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 324 = true))
    : ¬ (z 320 = true) ∨ ¬ (z 324 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg2, neg0, neg3] using c1747
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit321, neg0] using c1792
  have unit323 : (z 323 = true) := by
    simpa [unit322, unit321] using c1841
  simpa [unit322, unit323, neg3, neg1] using c1897

theorem derive57_3384 (z : ℕ → Bool)
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c3338 : ¬ (z 312 = true) ∨ ¬ (z 131 = true) ∨ (z 188 = true) ∨ ¬ (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    : (z 130 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit128 : (z 128 = true) := by
    simpa [neg3, neg0] using c717
  have unit131 : (z 131 = true) := by
    simpa [neg0, neg3] using c767
  have unit70 : (z 70 = true) := by
    simpa [neg10, neg9, unit128] using c620
  have unit71 : (z 71 = true) := by
    simpa [neg3, unit128, neg9] using c671
  have unit72 : ¬ (z 72 = true) := by
    simpa [neg1, unit131, neg8, neg0, neg2, neg4, neg5, neg6, neg7] using c3338
  simpa [unit72, unit71, unit128, unit70] using c666

theorem derive57_3386 (z : ℕ → Bool)
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 189 = true) ∨ (z 247 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit190 : (z 190 = true) := by
    simpa [neg2, neg0] using c926
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg3, neg2, neg0] using c930
  have unit132 : (z 132 = true) := by
    simpa [neg4, neg2, unit190] using c878
  have unit131 : (z 131 = true) := by
    simpa [neg1, unit132] using c818
  simpa [unit133, unit132, neg2, unit131] using c874

theorem derive57_3387 (z : ℕ → Bool)
    (c3384 : (z 130 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true))
    (c3386 : ¬ (z 191 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 189 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    : ¬ (z 312 = true) ∨ ¬ (z 189 = true) ∨ (z 126 = true) ∨ (z 129 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit130 : (z 130 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg2] using c3384
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit130, neg1, neg7, neg8] using c3386
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg7, neg6] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg6] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg5, neg4] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg4] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg0] using c1292
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit253] using c1184
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, unit253] using c1188
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit251, unit252] using c1136
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit251] using c1132
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1076
  simpa [unit192, unit191, unit193] using c1025

theorem derive57_3388 (z : ℕ → Bool)
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c3330 : ¬ (z 188 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 186 = true) ∨ (z 244 = true) ∨ (z 185 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3331 : ¬ (z 129 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 68 = true) ∨ (z 126 = true) ∨ (z 185 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c3332 : ¬ (z 166 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true) ∨ (z 224 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c3346 : ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 343 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c3365 : ¬ (z 273 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3382 : ¬ (z 320 = true) ∨ ¬ (z 324 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c3381 : (z 320 = true) ∨ (z 312 = true) ∨ (z 331 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3387 : ¬ (z 312 = true) ∨ ¬ (z 189 = true) ∨ (z 126 = true) ∨ (z 129 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true))
    : (z 67 = true) ∨ (z 66 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 114 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28⟩
  have unit223 : (z 223 = true) := by
    simpa [neg11, neg6] using c2625
  have unit278 : (z 278 = true) := by
    simpa [neg19, neg10] using c2533
  have unit119 : (z 119 = true) := by
    simpa [neg13, neg26] using c218
  have unit333 : (z 333 = true) := by
    simpa [neg17, neg18] using c2441
  have unit344 : (z 344 = true) := by
    simpa [neg28, neg27] using c45
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg0, neg25, neg2] using c470
  have unit65 : (z 65 = true) := by
    simpa [neg3, neg0] using c3177
  have unit68 : (z 68 = true) := by
    simpa [neg0, neg1] using c459
  have unit127 : (z 127 = true) := by
    simpa [neg8, unit125] using c567
  have unit63 : (z 63 = true) := by
    simpa [neg3, neg12, unit65] using c315
  have unit62 : (z 62 = true) := by
    simpa [unit63, neg26, neg3] using c265
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit119, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg13, unit62] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, neg15, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, neg16, unit60] using c63
  have unit113 : (z 113 = true) := by
    simpa [neg5, neg14, unit58] using c2815
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit127, neg9, neg23, neg24] using c3330
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit188, neg23, neg22] using c836
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, neg22] using c884
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, neg21, neg20] using c944
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, neg20] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit68, neg8, neg24] using c3331
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit129, neg24, neg9] using c728
  have unit189 : (z 189 = true) := by
    simpa [unit187, neg9] using c3059
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit113, neg4, neg7, neg11] using c3332
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, neg11, unit223] using c2579
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg19, unit278] using c2487
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg17, unit220, unit278] using c2438
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg17, unit333] using c2395
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit330, unit331, unit276, unit222, unit166, neg4, unit223, neg6, neg7, neg10, neg18, neg19, neg28] using c3346
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit331, unit276, unit277, unit222, unit166, neg4, unit223, neg6, neg7, neg10] using c3349
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit215, unit275, unit331, unit276] using c3365
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit222, unit223, neg6, neg10] using c3366
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit324, unit319, unit344] using c3382
  have unit312 : (z 312 = true) := by
    simpa [unit320, unit331, unit332, unit276, unit222, unit166, neg4, unit223, neg6, neg7, neg10, neg18, neg19, neg27, neg28] using c3381
  simpa [unit312, unit189, neg8, unit129, unit307, unit306, unit248, unit247, unit188, unit127] using c3387

theorem derive57_3389 (z : ℕ → Bool)
    (c3388 : (z 67 = true) ∨ (z 66 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 114 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    : (z 66 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 114 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 120 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28⟩
  have unit67 : (z 67 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg26, neg27, neg28] using c3388
  have unit125 : (z 125 = true) := by
    simpa [neg25, neg24, unit67] using c469
  have unit68 : ¬ (z 68 = true) := by
    simpa [neg0, unit67, neg1] using c465
  simpa [unit68, neg7, unit125, neg1] using c521

theorem derive57_3390 (z : ℕ → Bool)
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c3387 : ¬ (z 312 = true) ∨ ¬ (z 189 = true) ∨ (z 126 = true) ∨ (z 129 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    : ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 312 = true) ∨ (z 126 = true) ∨ (z 185 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg5, neg0] using c826
  have unit129 : (z 129 = true) := by
    simpa [neg7, neg0, neg8, neg1, neg2, neg3, neg4, neg5, neg6] using c3387
  simpa [neg10, neg9, unit187, unit129] using c727

theorem derive57_3391 (z : ℕ → Bool)
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c466 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 66 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c3330 : ¬ (z 188 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 186 = true) ∨ (z 244 = true) ∨ (z 185 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3390 : ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 312 = true) ∨ (z 126 = true) ∨ (z 185 = true) ∨ (z 243 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    : (z 68 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit245 : (z 245 = true) := by
    simpa [neg8, neg10] using c783
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg0, neg4, neg3] using c521
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg0, neg3, neg2] using c466
  have unit127 : (z 127 = true) := by
    simpa [neg4, unit125] using c567
  have unit69 : (z 69 = true) := by
    simpa [neg0, unit67] using c509
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit127, neg5, neg8, neg9] using c3330
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit188, neg8, unit245] using c836
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, neg7, neg6] using c944
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, neg6] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit307, unit306, unit248, unit247, unit188, unit127, neg1, neg4, neg9, neg10] using c3390
  have unit187 : (z 187 = true) := by
    simpa [neg5, unit189] using c3059
  have unit129 : (z 129 = true) := by
    simpa [neg9, neg5, unit187] using c728
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit129] using c668
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg9, unit127, unit129] using c672
  have unit70 : (z 70 = true) := by
    simpa [neg4, unit127, unit128] using c620
  simpa [unit71, unit70, unit127, unit69] using c616

theorem derive57_3392 (z : ℕ → Bool)
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c670 : (z 71 = true) ∨ (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 129 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true))
    (c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c872 : (z 189 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    : (z 189 = true) ∨ (z 188 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit190 : (z 190 = true) := by
    simpa [neg0, neg1] using c875
  have unit187 : (z 187 = true) := by
    simpa [neg10, neg0] using c3059
  have unit129 : (z 129 = true) := by
    simpa [neg11, neg10, unit187] using c728
  have unit130 : (z 130 = true) := by
    simpa [neg1, unit187, neg10] using c779
  have unit71 : (z 71 = true) := by
    simpa [neg8, neg6, unit129] using c670
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit70 : (z 70 = true) := by
    simpa [neg7, unit71] using c610
  have unit72 : (z 72 = true) := by
    simpa [unit71, neg6, unit70] using c666
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit129, unit71] using c716
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit130, unit72] using c766
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit131, unit73] using c816
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg0, unit75, unit131] using c872
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit133, neg0, unit190] using c928
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg2, neg5] using c986
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg0] using c2958
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg5] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg4, neg3] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg3] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg9] using c1292
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit253] using c1184
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, unit253] using c1188
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit251, unit252] using c1136
  simpa [unit195, unit194, unit251, unit193] using c1132

theorem derive57_3393 (z : ℕ → Bool)
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, neg1, neg4] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg4] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg3, neg2] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg2] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg5] using c1292
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit253] using c1184
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, unit253] using c1188
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit251, unit252] using c1136
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit251] using c1132
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1076
  simpa [unit192, neg0, unit193] using c1025

theorem derive57_3394 (z : ℕ → Bool)
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c998 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 304 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c3392 : (z 189 = true) ∨ (z 188 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 185 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c3393 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    : (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 344 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit304 : (z 304 = true) := by
    simpa [neg7, neg8] using c891
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg0, neg12, unit304] using c998
  have unit307 : (z 307 = true) := by
    simpa [neg0, unit305] using c1041
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg13, neg7, unit305] using c943
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg1] using c934
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg8, neg9, unit246] using c835
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit247, unit307, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg10] using c3392
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c826
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg11, neg10, unit187] using c727
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, neg2] using c718
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit191 : (z 191 = true) := by
    simpa [unit247, unit307, neg0, neg1, neg5] using c3393
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit191] using c926
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit247, unit189, unit191] using c930
  have unit132 : (z 132 = true) := by
    simpa [unit188, unit189, unit190] using c878
  simpa [unit133, unit132, unit189, unit131] using c874

theorem derive57_3395 (z : ℕ → Bool)
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c3394 : (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 344 = true) ∨ (z 343 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c939 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 344 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit304 : (z 304 = true) := by
    simpa [neg6, neg7] using c891
  have unit245 : (z 245 = true) := by
    simpa [neg8, neg10] using c783
  have unit306 : (z 306 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3394
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit306] using c992
  have unit247 : (z 247 = true) := by
    simpa [neg6, unit304, unit305] using c944
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg6, unit245, unit247] using c888
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit304, neg0] using c939
  have unit187 : (z 187 = true) := by
    simpa [neg5, unit189] using c3059
  have unit188 : (z 188 = true) := by
    simpa [neg8, unit245, unit246] using c836
  simpa [unit189, unit188, unit245, unit187] using c832

theorem derive57_3396 (z : ℕ → Bool)
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit246 : (z 246 = true) := by
    simpa [neg3, neg0] using c884
  simpa [neg1, neg0, neg2, unit246] using c940

theorem derive57_3397 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c3327 : ¬ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c3328 : ¬ (z 170 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true))
    (c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c3329 : ¬ (z 122 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c3389 : (z 66 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 114 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 120 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c3332 : ¬ (z 166 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true) ∨ (z 224 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c3346 : ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 343 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3382 : ¬ (z 320 = true) ∨ ¬ (z 324 = true) ∨ (z 319 = true) ∨ ¬ (z 344 = true))
    (c3381 : (z 320 = true) ∨ (z 312 = true) ∨ (z 331 = true) ∨ (z 332 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3391 : (z 68 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c3395 : ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 344 = true) ∨ (z 343 = true))
    (c3396 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 245 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c780 : (z 244 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    : (z 184 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit278 : (z 278 = true) := by
    simpa [neg10, neg1] using c2533
  have unit119 : (z 119 = true) := by
    simpa [neg4, neg22] using c218
  have unit333 : (z 333 = true) := by
    simpa [neg8, neg9] using c2441
  have unit226 : (z 226 = true) := by
    simpa [neg11, neg13] using c2775
  have unit304 : (z 304 = true) := by
    simpa [neg14, neg15] using c891
  have unit245 : (z 245 = true) := by
    simpa [neg16, neg18] using c783
  have unit183 : (z 183 = true) := by
    simpa [neg21, neg20] using c525
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg24, neg25] using c3322
  have unit344 : (z 344 = true) := by
    simpa [neg25, neg24] using c45
  have unit186 : (z 186 = true) := by
    simpa [neg0, unit183] using c3024
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit240, neg21, neg0] using c577
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit126, neg3, neg4, neg5, neg11, neg12, neg13, neg19, neg20, neg22, neg23] using c3327
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit169, neg11, unit226] using c2729
  have unit223 : (z 223 = true) := by
    simpa [neg2, unit225] using c2625
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit126, neg3, unit119, neg5, neg7, neg12, neg13, neg19, neg21, neg22] using c3328
  have unit114 : (z 114 = true) := by
    simpa [unit170, neg5, neg12] using c2820
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit126, neg3, neg19, neg21, neg22, neg23] using c3329
  have unit64 : (z 64 = true) := by
    simpa [unit122, neg3, neg22] using c321
  have unit124 : (z 124 = true) := by
    simpa [neg19, unit122] using c417
  have unit66 : (z 66 = true) := by
    simpa [unit124, unit64, unit168, unit114, unit225, unit169, unit126, unit186, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, unit304, neg14, unit245, neg16, neg17, neg19, neg20, neg22, neg24, neg25] using c3389
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit66] using c360
  have unit63 : (z 63 = true) := by
    simpa [unit64, neg3, unit65] using c315
  have unit62 : (z 62 = true) := by
    simpa [unit63, neg22, unit64] using c265
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit119, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg4, unit62] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, neg6, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, neg7, unit60] using c63
  have unit113 : (z 113 = true) := by
    simpa [unit114, neg5, unit58] using c2815
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit113, unit168, unit169, neg2] using c3332
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, neg2, unit223] using c2579
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg10, unit278] using c2487
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg8, unit220, unit278] using c2438
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg8, unit333] using c2395
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit222, unit223, unit225, neg1] using c3366
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit331, unit276, unit277, unit222, unit166, unit168, unit223, unit225, unit169, neg1] using c3349
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit330, unit331, unit276, unit222, unit166, unit168, unit223, unit225, unit169, neg1, neg9, neg10, neg25] using c3346
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit324, unit319, unit344] using c3382
  have unit312 : (z 312 = true) := by
    simpa [unit320, unit331, unit332, unit276, unit222, unit166, unit168, unit223, unit225, unit169, neg1, neg9, neg10, neg24, neg25] using c3381
  have unit68 : (z 68 = true) := by
    simpa [unit312, unit66, unit124, unit126, unit186, unit304, neg14, neg16, neg17, neg18] using c3391
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit68] using c460
  have unit125 : (z 125 = true) := by
    simpa [neg20, neg19, unit67] using c469
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit125, unit67] using c516
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c617
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit128, unit69, unit127, unit312, unit186, neg14, neg15, neg16, neg17, neg18, unit344, neg25] using c3395
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit304, unit245] using c3396
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c933
  have unit189 : (z 189 = true) := by
    simpa [unit247, unit246, unit245] using c887
  have unit188 : (z 188 = true) := by
    simpa [neg16, unit245, unit246] using c836
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit245, unit189] using c831
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg16, unit186, unit188] using c780
  have unit129 : (z 129 = true) := by
    simpa [neg17, unit186, unit187] using c728
  simpa [unit130, unit129, unit186, unit128] using c724

theorem derive57_3398 (z : ℕ → Bool)
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c3396 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 245 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    : (z 248 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit187 : (z 187 = true) := by
    simpa [neg4, neg9] using c725
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, neg5, neg7] using c3396
  have unit246 : (z 246 = true) := by
    simpa [unit247, neg0] using c933
  have unit189 : (z 189 = true) := by
    simpa [unit247, unit246, neg7] using c887
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, neg6, neg5] using c944
  have unit249 : (z 249 = true) := by
    simpa [neg0, unit247] using c983
  have unit188 : (z 188 = true) := by
    simpa [neg8, neg7, unit246] using c836
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, neg5] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit130 : (z 130 = true) := by
    simpa [neg4, unit187, unit188] using c778
  have unit129 : (z 129 = true) := by
    simpa [neg2, unit130] using c718
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit72 : ¬ (z 72 = true) := by
    simpa [neg4, neg2, unit130] using c722
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg9, neg3, unit129] using c672
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit247, unit133, unit189] using c930
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg0, unit134, unit190] using c980
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, neg0, unit249] using c1036
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit310 : (z 310 = true) := by
    simpa [neg10, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg1] using c1292
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  simpa [unit195, unit251, unit252, unit253] using c1186

theorem derive57_3399 (z : ℕ → Bool)
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c3393 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 187 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit304 : (z 304 = true) := by
    simpa [neg4, neg5] using c891
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg0, neg1] using c934
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg0, neg4, unit304] using c944
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg5, neg6, unit246] using c835
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, neg3] using c826
  have unit191 : (z 191 = true) := by
    simpa [neg0, unit307, unit306, neg1, neg2] using c3393
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit249 : (z 249 = true) := by
    simpa [unit305, neg0, unit191] using c985
  have unit133 : (z 133 = true) := by
    simpa [unit189, unit190, unit191] using c928
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg1, unit190] using c982
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, neg1] using c1038
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit310 : (z 310 = true) := by
    simpa [neg7, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg2] using c1292
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit195 : (z 195 = true) := by
    simpa [unit251, unit252, unit253] using c1186
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit195] using c1126
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit251, unit193, unit195] using c1130
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit250, unit192, unit194] using c1080
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1067
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit192] using c1024
  simpa [unit134, unit133, unit135] using c968

theorem derive57_3400 (z : ℕ → Bool)
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3398 : (z 248 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 345 = true))
    (c3399 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 187 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 345 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c939 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit187 : (z 187 = true) := by
    simpa [neg3, neg8] using c725
  have unit304 : (z 304 = true) := by
    simpa [neg4, neg5] using c891
  have unit248 : (z 248 = true) := by
    simpa [neg0, neg1, neg2, neg3, unit304, neg4, neg6, neg7, neg8, neg9] using c3398
  have unit247 : (z 247 = true) := by
    simpa [unit248, neg0, unit187, neg4, neg5, neg7, neg9] using c3399
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg4, neg6, unit247] using c888
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit304, unit248] using c939
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, neg6, unit187] using c832
  simpa [unit188, neg7, neg6, unit246] using c836

theorem derive57_3401 (z : ℕ → Bool)
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c939 : (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 248 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg4, neg5, neg0] using c888
  have unit246 : (z 246 = true) := by
    simpa [neg0, neg3, neg1] using c939
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, neg5, neg2] using c832
  simpa [unit188, neg6, neg5, unit246] using c836

theorem derive57_3402 (z : ℕ → Bool)
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    : (z 132 = true) ∨ ¬ (z 133 = true) ∨ (z 130 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit131 : (z 131 = true) := by
    simpa [neg2, neg0] using c817
  simpa [neg0, unit131, neg1] using c868

theorem derive57_3403 (z : ℕ → Bool)
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c3402 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ (z 130 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c872 : (z 189 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1269 : (z 197 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 83 = true))
    (c522 : (z 182 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1321 : (z 84 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    (c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c1621 : (z 90 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c1610 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1693 : (z 343 = true) ∨ (z 318 = true) ∨ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1715 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 93 = true))
    (c1748 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 319 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true))
    (c1774 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 149 = true))
    (c1760 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c1809 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1782 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 206 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1824 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 150 = true))
    (c1865 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 96 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1874 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 151 = true))
    (c1910 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c1921 : (z 96 = true) ∨ (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 152 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2619 : (z 224 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1971 : (z 97 = true) ∨ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c2379 : (z 162 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    : ¬ (z 131 = true) ∨ ¬ (z 137 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 134 = true) ∨ (z 195 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 313 = true) ∨ (z 254 = true) ∨ ¬ (z 133 = true) ∨ (z 189 = true) ∨ (z 130 = true) ∨ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31⟩
  have unit196 : (z 196 = true) := by
    simpa [neg5, neg2] using c1175
  have unit132 : (z 132 = true) := by
    simpa [neg9, neg11] using c3402
  have unit278 : (z 278 = true) := by
    simpa [neg22, neg16] using c2533
  have unit344 : (z 344 = true) := by
    simpa [neg31, neg30] using c45
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg11, neg0] using c768
  have unit75 : ¬ (z 75 = true) := by
    simpa [neg10, neg0, neg9] using c872
  have unit74 : (z 74 = true) := by
    simpa [neg11, neg0, unit132] using c820
  have unit71 : (z 71 = true) := by
    simpa [unit129, neg13, neg14] using c671
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit75, unit74, neg0] using c816
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, neg4] using c965
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit73, unit74] using c760
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit72, unit71, neg13] using c666
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg2, unit80, neg3] using c1122
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, neg1] using c1115
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit70, unit71] using c610
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, neg1] using c1168
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit68 : (z 68 = true) := by
    simpa [unit69, unit70] using c559
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit139, neg5, unit196] using c1228
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit139, unit83] using c1269
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg27, unit68, neg15] using c522
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit122 : (z 122 = true) := by
    simpa [neg26, unit124] using c417
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, neg8, neg6] using c1336
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit142 : (z 142 = true) := by
    simpa [unit84, unit141, unit140] using c1321
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit65 : (z 65 = true) := by
    simpa [neg26, unit122, neg18] using c371
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg29, neg28, unit122] using c322
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, neg12, neg7] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg6] using c1384
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit64, unit65] using c310
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit64] using c259
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, neg7] using c1442
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit257, unit143, unit199] using c1430
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit145 : (z 145 = true) := by
    simpa [unit87, unit144, unit143] using c1471
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit87, unit86] using c1460
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, neg19] using c216
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit201, unit257, unit258] using c1486
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit201, unit145] using c1527
  have unit89 : (z 89 = true) := by
    simpa [unit88, unit87] using c1509
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit259, unit315, unit316] using c1544
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit88, unit89, unit146] using c1565
  have unit204 : (z 204 = true) := by
    simpa [unit260, unit202, unit146] using c1577
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit319 : (z 319 = true) := by
    simpa [unit317, unit316] using c3347
  have unit148 : (z 148 = true) := by
    simpa [unit90, unit147, unit146] using c1621
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit90, unit89] using c1610
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit260, unit204] using c1635
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, neg21] using c64
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit92 : (z 92 = true) := by
    simpa [unit91, unit90] using c1659
  have unit320 : (z 320 = true) := by
    simpa [neg31, unit318, unit262] using c1693
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit206, unit148] using c1724
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit91, unit92, unit149] using c1715
  have unit321 : (z 321 = true) := by
    simpa [unit320, unit344, unit319] using c1748
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit320, unit262] using c1740
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit263, unit205] using c1732
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit170 : (z 170 = true) := by
    simpa [unit114, neg20, neg25] using c2820
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit207, unit149] using c1774
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit93, unit92] using c1760
  have unit95 : (z 95 = true) := by
    simpa [unit94, unit93] using c1809
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg30, unit264, unit320] using c1796
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit321, unit263] using c1790
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit264, unit206] using c1782
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, unit170] using c2766
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg24, unit113, neg20] using c2772
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit208, unit150] using c1824
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit94, unit95, unit152] using c1865
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, unit321] using c1842
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit322, unit208, unit264] using c1838
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit265, unit207] using c1832
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit169, neg24, neg23] using c2729
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit266, unit152, unit208] using c1880
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit209, unit151] using c1874
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit96, unit95] using c1910
  have unit154 : (z 154 = true) := by
    simpa [unit96, unit153, unit152] using c1921
  have unit324 : (z 324 = true) := by
    simpa [unit323, unit322] using c1891
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c1884
  have unit166 : (z 166 = true) := by
    simpa [neg17, unit168, unit110] using c2619
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit223 : (z 223 = true) := by
    simpa [neg17, unit225] using c2625
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit155 : (z 155 = true) := by
    simpa [unit97, unit154, unit153] using c1971
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit266] using c1933
  have unit222 : (z 222 = true) := by
    simpa [neg16, neg17, unit166] using c2577
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit211, unit267, unit268] using c1986
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg31, unit268, unit324] using c1996
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg22, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit221, unit107, unit165] using c2472
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit326, unit212, unit268] using c2038
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit212, unit154] using c2024
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c2083
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg22, unit278] using c2487
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit270, unit156, unit212] using c2080
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit214, unit270, unit271] using c2136
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit162, unit220, unit219] using c2379
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c2184
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c2233
  simpa [unit218, unit276, unit275, unit274] using c2337

theorem derive57_3404 (z : ℕ → Bool)
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c566 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 68 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true))
    : ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ (z 185 = true) ∨ (z 123 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg6, neg4, neg0] using c672
  have unit72 : (z 72 = true) := by
    simpa [neg1, neg0, neg3] using c721
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit71, unit72] using c660
  have unit69 : (z 69 = true) := by
    simpa [unit70, unit71] using c609
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit70, unit69, neg5] using c566
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit68, unit69] using c510
  have unit124 : (z 124 = true) := by
    simpa [unit68, neg2, neg5] using c520
  simpa [unit67, neg7, unit124, neg2] using c470

theorem derive57_3405 (z : ℕ → Bool)
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c522 : (z 182 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    : ¬ (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 121 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit69 : (z 69 = true) := by
    simpa [neg0, neg3, neg1] using c615
  have unit68 : (z 68 = true) := by
    simpa [unit69, neg4, neg0] using c565
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg7, unit68, neg4] using c522
  have unit67 : (z 67 = true) := by
    simpa [unit68, neg2, unit69] using c515
  have unit122 : (z 122 = true) := by
    simpa [neg6, unit124] using c417
  have unit65 : (z 65 = true) := by
    simpa [neg6, unit122, neg5] using c371
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg9, neg8, unit122] using c322
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit122] using c365
  simpa [unit66, unit65, unit67] using c410

theorem derive57_3406 (z : ℕ → Bool)
    (c3400 : ¬ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 345 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3401 : ¬ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c3404 : ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ (z 185 = true) ∨ (z 123 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c3405 : ¬ (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 121 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c819 : (z 188 = true) ∨ (z 130 = true) ∨ (z 132 = true) ∨ ¬ (z 74 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true))
    (c3285 : ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) ∨ (z 343 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c3403 : ¬ (z 131 = true) ∨ ¬ (z 137 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 134 = true) ∨ (z 195 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 313 = true) ∨ (z 254 = true) ∨ ¬ (z 133 = true) ∨ (z 189 = true) ∨ (z 130 = true) ∨ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ ¬ (z 126 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg2, neg3, neg4, neg16, neg17, neg18, neg19, neg20, neg25] using c3400
  have unit187 : (z 187 = true) := by
    simpa [neg4, neg20] using c725
  have unit304 : (z 304 = true) := by
    simpa [neg16, neg17] using c891
  have unit344 : (z 344 = true) := by
    simpa [neg26, neg25] using c45
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, unit187, unit304, neg16, neg18, neg19] using c3401
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg0] using c934
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, neg16, unit304] using c944
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg17, neg19, unit246] using c835
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg19, neg4, unit188] using c777
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit130, neg1, neg2, neg3, neg5, neg20, neg21] using c3404
  have unit71 : (z 71 = true) := by
    simpa [unit129, neg2, neg3] using c671
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit71, neg1, neg3, neg5, neg8, neg21, neg22, neg23, neg24] using c3405
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, neg2] using c665
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit132 : (z 132 = true) := by
    simpa [unit188, unit130, unit74] using c819
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit191 : (z 191 = true) := by
    simpa [unit247, unit189, unit133] using c927
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit249 : (z 249 = true) := by
    simpa [unit305, unit247, unit191] using c985
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg0, unit190] using c982
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit192, unit134] using c1024
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, neg0] using c1038
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit310 : (z 310 = true) := by
    simpa [neg25, unit308, unit252] using c1193
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit312, unit344, unit310] using c1298
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, unit311, unit251, neg26] using c3285
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  simpa [unit131, unit137, unit194, unit136, unit134, unit195, unit255, unit313, unit254, unit133, unit189, unit130, unit312, neg2, neg3, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg21, neg22, neg23, neg24, neg25, neg26] using c3403

theorem derive57_3407 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true))
    (c3326 : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c3397 : (z 184 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c3400 : ¬ (z 312 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 345 = true))
    (c3406 : ¬ (z 248 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ (z 186 = true) ∨ ¬ (z 126 = true) ∨ (z 280 = true) ∨ (z 224 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ (z 279 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ ¬ (z 245 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3396 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 245 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c466 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 66 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true))
    (c3285 : ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) ∨ (z 343 = true))
    (c316 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 63 = true))
    (c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1171 : (z 81 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true))
    (c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true))
    (c1222 : (z 196 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true))
    (c1369 : (z 199 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 85 = true))
    (c2820 : (z 114 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1459 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1515 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 89 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c1560 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1598 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 316 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2572 : (z 223 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    (c1609 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1665 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 92 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c3119 : (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 220 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c1710 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2419 : (z 220 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 106 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c1759 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2320 : (z 104 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true))
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    : (z 228 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 174 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit304 : (z 304 = true) := by
    simpa [neg1, neg2] using c891
  have unit245 : (z 245 = true) := by
    simpa [neg3, neg5] using c783
  have unit183 : (z 183 = true) := by
    simpa [neg9, neg7] using c525
  have unit344 : (z 344 = true) := by
    simpa [neg15, neg14] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit344, unit291] using c3084
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit342 : (z 342 = true) := by
    simpa [unit289, unit344] using c2861
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg14, unit341, unit286] using c2843
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit173 : (z 173 = true) := by
    simpa [neg8, unit231, neg11] using c131
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, neg8] using c79
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit115 : (z 115 = true) := by
    simpa [neg0, unit172, unit173] using c24
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg0, unit172] using c2826
  have unit226 : (z 226 = true) := by
    simpa [unit227, neg0] using c2775
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit116 : (z 116 = true) := by
    simpa [unit115, neg10, neg11] using c3325
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit173, unit115] using c72
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit118 : (z 118 = true) := by
    simpa [unit117, neg8, unit116] using c124
  have unit119 : (z 119 = true) := by
    simpa [unit118, neg10] using c218
  have unit121 : (z 121 = true) := by
    simpa [neg10, neg12, unit119] using c274
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit171, unit282, unit226, unit227] using c3326
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit184 : (z 184 = true) := by
    simpa [unit280, unit224, unit121, unit118, unit171, unit117, unit116, unit334, unit335, unit279, unit227, unit115, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg9, neg10, neg13, neg14, neg15] using c3397
  have unit126 : (z 126 = true) := by
    simpa [neg9, unit183, unit184] using c578
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg4, unit184] using c676
  have unit127 : (z 127 = true) := by
    simpa [neg4, unit184, unit183] using c629
  have unit187 : (z 187 = true) := by
    simpa [unit186, neg4] using c725
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit184, unit126] using c624
  have unit125 : (z 125 = true) := by
    simpa [unit126, unit183, unit127] using c573
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit128, unit127, unit186, neg1, neg2, unit245, neg3, neg4, neg14] using c3400
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit125, unit128, unit127, unit186, unit126, unit280, unit224, unit121, unit119, unit171, unit116, unit279, unit226, unit227, unit115, neg1, neg2, unit245, neg3, neg4, neg6, neg9, neg10, neg13, neg14, neg15] using c3406
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit304, unit245] using c3396
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c933
  have unit189 : (z 189 = true) := by
    simpa [unit247, unit246, unit245] using c887
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, neg1, unit304] using c944
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit188 : (z 188 = true) := by
    simpa [neg3, unit245, unit246] using c836
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit130 : (z 130 = true) := by
    simpa [unit186, unit187, unit188] using c778
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit130] using c718
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit186, unit128, unit130] using c722
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg4, unit127, unit129] using c672
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit70 : (z 70 = true) := by
    simpa [unit71, unit72] using c659
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit71, unit70, unit127] using c616
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit247, unit133, unit189] using c930
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit69, unit70] using c560
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, unit248, unit249] using c1036
  have unit124 : (z 124 = true) := by
    simpa [unit68, unit125, unit126] using c520
  have unit67 : (z 67 = true) := by
    simpa [unit68, unit69] using c509
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg6, unit124] using c418
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit68, unit67, unit124] using c466
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit310 : (z 310 = true) := by
    simpa [neg14, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit64 : (z 64 = true) := by
    simpa [unit122, unit121, neg10] using c321
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit66, unit67] using c410
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit312, unit344, unit310] using c1298
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, unit311, unit251, neg15] using c3285
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit65, unit64, unit121] using c316
  have unit79 : (z 79 = true) := by
    simpa [unit78, unit77] using c1009
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg15, unit309, unit311] using c1243
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit63, unit64] using c260
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit192, unit136] using c1077
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit78, unit79, unit136] using c1065
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, unit253] using c1185
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit194, unit136] using c1124
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit80, unit79] using c1110
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit139 : (z 139 = true) := by
    simpa [unit81, unit138, unit137] using c1171
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1159
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, unit139] using c1215
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit196, unit82, unit138] using c1222
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit83, unit82] using c1260
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit140, unit196, unit197] using c1278
  have unit85 : (z 85 = true) := by
    simpa [unit84, unit83] using c1309
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit84, unit85, unit142] using c1365
  have unit143 : (z 143 = true) := by
    simpa [unit199, unit141, unit85] using c1369
  have unit170 : (z 170 = true) := by
    simpa [unit114, unit171, unit115] using c2820
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit86, unit85] using c1410
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit169 : (z 169 = true) := by
    simpa [unit113, unit170, unit171] using c2770
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit86] using c1459
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit225 : (z 225 = true) := by
    simpa [unit283, unit227, unit169] using c2727
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit226, unit170] using c2723
  have unit167 : (z 167 = true) := by
    simpa [unit111, unit168, unit169] using c2670
  have unit316 : (z 316 = true) := by
    simpa [neg14, unit314, unit258] using c1493
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, unit145] using c1515
  have unit317 : (z 317 = true) := by
    simpa [neg15, unit315, unit259] using c1543
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit166 : (z 166 = true) := by
    simpa [unit110, unit167, unit168] using c2620
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit89, unit88] using c1560
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit344, unit316] using c1598
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit223, unit109, unit167] using c2572
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit110, unit109, unit166] using c2566
  have unit91 : (z 91 = true) := by
    simpa [unit90, unit89] using c1609
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg14, unit261, unit317] using c1646
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit223, unit222] using c2529
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c2510
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit90, unit91, unit148] using c1665
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit263, unit149, unit205] using c1730
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit206, unit148] using c1724
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, unit279, unit278] using c2487
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit223] using c3119
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit92, unit91] using c1710
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, unit206] using c1776
  have unit219 : (z 219 = true) := by
    simpa [unit277, unit221, unit163] using c2427
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit162 : (z 162 = true) := by
    simpa [unit220, unit164, unit106] using c2419
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit163] using c2416
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit94 : (z 94 = true) := by
    simpa [unit93, unit92] using c1759
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c1825
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit160 : (z 160 = true) := by
    simpa [unit104, unit161, unit162] using c2320
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit208, unit94, unit150] using c1822
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit104, unit103, unit160] using c2266
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit152, unit208, unit209] using c1878
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit103] using c2210
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit273, unit159, unit217] using c2230
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2159
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit156 : (z 156 = true) := by
    simpa [unit214, unit213, unit212] using c2079
  simpa [unit214, unit100, unit156, unit158] using c2122

theorem derive57_3408 (z : ℕ → Bool)
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit118 : (z 118 = true) := by
    simpa [neg0, neg6, neg4] using c223
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg5, neg0] using c173
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg3, unit118] using c123
  simpa [neg1, unit116, neg2, unit117] using c71

theorem derive57_3409 (z : ℕ → Bool)
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    : (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg0, neg2] using c318
  simpa [unit122, neg0, neg1] using c367

theorem derive57_3410 (z : ℕ → Bool)
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3407 : (z 228 = true) ∨ (z 303 = true) ∨ (z 302 = true) ∨ (z 244 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 174 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    : (z 185 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 174 = true) ∨ (z 241 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg13, neg14] using c3322
  have unit242 : (z 242 = true) := by
    simpa [neg7, unit240] using c633
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg0, neg7, unit242] using c686
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, neg5, neg4] using c794
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, neg4] using c842
  simpa [neg1, unit303, unit302, unit244, neg0, unit243, neg2, neg3, neg6, neg8, neg9, neg10, neg11, neg12, neg13, neg14] using c3407

theorem derive57_3411 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c3323 : ¬ (z 179 = true) ∨ (z 178 = true) ∨ (z 235 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c3409 : (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3408 : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c3410 : (z 185 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 174 = true) ∨ (z 241 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true) ∨ (z 178 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    : (z 181 = true) ∨ (z 178 = true) ∨ ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : (z 344 = true) := by
    simpa [neg4, neg3] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit344, unit291] using c3084
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit290, neg2, unit232] using c238
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit342 : (z 342 = true) := by
    simpa [unit289, unit344] using c2861
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg3, unit341, unit286] using c2843
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg1, unit235, neg3, neg4] using c3323
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg1] using c375
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit180, unit236] using c438
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg3, neg4] using c3322
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit179, unit235, unit236] using c386
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit177 : (z 177 = true) := by
    simpa [neg1, unit179] using c325
  have unit175 : (z 175 = true) := by
    simpa [neg2, unit233, unit177] using c231
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, neg2] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit296, unit238, unit240] using c535
  have unit120 : (z 120 = true) := by
    simpa [neg1, unit177, neg2] using c279
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit237, unit179, neg0] using c427
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg0] using c525
  have unit121 : (z 121 = true) := by
    simpa [unit123, unit120] using c3409
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit115 : (z 115 = true) := by
    simpa [unit119, unit173, unit174, unit120, unit175, neg2] using c3408
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit229, unit115, unit173] using c26
  have unit185 : (z 185 = true) := by
    simpa [unit228, unit123, neg0, unit301, unit300, unit174, unit241, unit182, unit120, unit175, unit177, neg1, neg3, neg4] using c3410
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit241, unit183, unit185] using c630
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit185] using c626
  have unit126 : (z 126 = true) := by
    simpa [unit182, unit183, unit184] using c578
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit127, unit126, unit183] using c574
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit125, unit126] using c518
  simpa [unit124, unit123, unit125] using c467

theorem derive57_3412 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c3323 : ¬ (z 179 = true) ∨ (z 178 = true) ∨ (z 235 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3411 : (z 181 = true) ∨ (z 178 = true) ∨ ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c3408 : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c3326 : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2669 : (z 225 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2570 : (z 109 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2470 : (z 107 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1169 : (z 195 = true) ∨ (z 137 = true) ∨ (z 139 = true) ∨ ¬ (z 81 = true))
    (c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c3116 : ¬ (z 198 = true) ∨ (z 136 = true) ∨ ¬ (z 196 = true) ∨ (z 254 = true) ∨ (z 195 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1322 : (z 198 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true))
    (c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2137 : (z 214 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1428 : (z 143 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1469 : (z 201 = true) ∨ (z 143 = true) ∨ (z 145 = true) ∨ ¬ (z 87 = true))
    (c1465 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 88 = true))
    (c2077 : (z 270 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1922 : (z 210 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1879 : (z 152 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    : (z 178 = true) ∨ ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : (z 344 = true) := by
    simpa [neg3, neg2] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit344, unit291] using c3084
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit290, neg1, unit232] using c238
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg2, neg3] using c3322
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit342 : (z 342 = true) := by
    simpa [unit289, unit344] using c2861
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg2, unit341, unit286] using c2843
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, unit235, neg2, neg3] using c3323
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg0] using c375
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit179, unit235, unit236] using c386
  have unit177 : (z 177 = true) := by
    simpa [neg0, unit179] using c325
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit180, unit236] using c438
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit175 : (z 175 = true) := by
    simpa [neg1, unit233, unit177] using c231
  have unit120 : (z 120 = true) := by
    simpa [neg0, unit177, neg1] using c279
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit296, unit238, unit240] using c535
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, neg1] using c181
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3411
  have unit123 : (z 123 = true) := by
    simpa [unit179, unit180, unit181] using c428
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit124 : (z 124 = true) := by
    simpa [unit182, unit181, unit180] using c479
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit181, unit123] using c474
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit122 : (z 122 = true) := by
    simpa [unit123, unit180, unit124] using c423
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c318
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg0, unit120, unit122] using c322
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit179, unit121, unit123] using c372
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c359
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg1, unit120] using c223
  have unit115 : (z 115 = true) := by
    simpa [unit119, unit173, unit174, unit120, unit175, neg1] using c3408
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c309
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit123] using c415
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit175, unit119] using c173
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit229, unit115, unit173] using c26
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, unit175] using c3325
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, unit120] using c266
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit126 : (z 126 = true) := by
    simpa [unit68, unit125, unit124] using c521
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit183, unit69, unit125] using c572
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit127, unit183, unit184] using c628
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit171, unit282, unit226, unit227] using c3326
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit185, unit241, unit242] using c686
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit130 : (z 130 = true) := by
    simpa [unit186, unit128, unit72] using c719
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit59] using c5
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, unit114, unit171] using c2816
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit131 : (z 131 = true) := by
    simpa [unit73, unit130, unit129] using c771
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit188 : (z 188 = true) := by
    simpa [unit244, unit186, unit130] using c777
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit228, unit114, unit115] using c2822
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, unit114] using c2760
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit246 : (z 246 = true) := by
    simpa [unit302, unit244, unit188] using c835
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit169, unit227, unit226] using c2729
  have unit167 : (z 167 = true) := by
    simpa [unit225, unit169, unit111] using c2669
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit247, unit133, unit189] using c930
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit166 : (z 166 = true) := by
    simpa [unit110, unit167, unit168] using c2620
  have unit165 : (z 165 = true) := by
    simpa [unit109, unit166, unit167] using c2570
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c976
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit77, unit78, unit135] using c1015
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit222 : (z 222 = true) := by
    simpa [unit280, unit224, unit166] using c2577
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit165] using c2516
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c2460
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, unit248, unit249] using c1036
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit136, unit192, unit193] using c1078
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit79, unit78] using c1060
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, unit279, unit278] using c2487
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit163 : (z 163 = true) := by
    simpa [unit107, unit164, unit165] using c2470
  have unit162 : (z 162 = true) := by
    simpa [unit106, unit163, unit164] using c2420
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit81 : (z 81 = true) := by
    simpa [unit80, unit79] using c1109
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit162] using c2366
  have unit310 : (z 310 = true) := by
    simpa [neg2, unit308, unit252] using c1193
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit139 : (z 139 = true) := by
    simpa [unit195, unit137, unit81] using c1169
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit80, unit81, unit138] using c1165
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit218, unit162] using c2323
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit251] using c3288
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit197 : (z 197 = true) := by
    simpa [unit253, unit195, unit139] using c1227
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit196, unit138] using c1224
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit82, unit81] using c1210
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit136, unit196, unit254, unit195] using c3116
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit197, unit139] using c1274
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1259
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit273, unit159, unit217] using c2230
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit198, unit84, unit140] using c1322
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit141] using c1315
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit85, unit84] using c1360
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit214, unit272, unit271] using c2137
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit87 : (z 87 = true) := by
    simpa [unit86, unit85] using c1409
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit143, unit199, unit200] using c1428
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit145 : (z 145 = true) := by
    simpa [unit201, unit143, unit87] using c1469
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit86, unit87, unit144] using c1465
  have unit212 : (z 212 = true) := by
    simpa [unit270, unit214, unit156] using c2077
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit201, unit257, unit258] using c1486
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit201, unit145] using c1527
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit212, unit156] using c2023
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit259, unit315, unit316] using c1544
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit204 : (z 204 = true) := by
    simpa [unit260, unit202, unit146] using c1577
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit210, unit96, unit154] using c1922
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit319 : (z 319 = true) := by
    simpa [unit317, unit316] using c3347
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit260, unit204] using c1635
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit152, unit210, unit209] using c1879
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c1826
  simpa [unit207, unit206, unit263, unit205] using c1732

theorem derive57_3413 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3412 : (z 178 = true) ∨ ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3146 : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3142 : (z 180 = true) ∨ (z 182 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg1, neg2] using c3322
  have unit344 : (z 344 = true) := by
    simpa [neg2, neg1] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit344, unit291] using c3084
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit342 : (z 342 = true) := by
    simpa [unit289, unit344] using c2861
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg1, unit341, unit286] using c2843
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit290, neg0, unit232] using c238
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit178 : (z 178 = true) := by
    simpa [neg0, neg1, neg2] using c3412
  have unit177 : (z 177 = true) := by
    simpa [neg0, unit178] using c276
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit236, unit235, unit177] using c3146
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit240] using c533
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit296, unit238, unit240] using c535
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c484
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit293, unit235, unit237] using c385
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  simpa [unit180, unit182, unit179, unit238, unit234, unit177, neg0] using c3142

theorem derive57_3414 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3413 : ¬ (z 176 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c3315 : (z 176 = true) ∨ (z 178 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c398 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 292 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c84 : (z 173 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2834 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c2735 : (z 340 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c2647 : (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 339 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2536 : (z 222 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c998 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 304 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c2439 : (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 278 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c2047 : (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 327 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1982 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1989 : (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 269 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c3282 : (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1936 : (z 210 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1625 : (z 204 = true) ∨ (z 203 = true) ∨ (z 205 = true))
    (c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1786 : (z 207 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    : (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : (z 344 = true) := by
    simpa [neg1, neg0] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit344, unit291] using c3084
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit342 : (z 342 = true) := by
    simpa [unit289, unit344] using c2861
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit289] using c3131
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg0, unit341, unit286] using c2843
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, neg1] using c3322
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, neg1] using c3413
  have unit234 : (z 234 = true) := by
    simpa [unit176, unit233, unit232] using c237
  have unit178 : (z 178 = true) := by
    simpa [unit176, unit285, unit230, unit231] using c3315
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit236] using c334
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit234, unit178] using c281
  have unit293 : (z 293 = true) := by
    simpa [neg1, unit291, unit235] using c343
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c225
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit235] using c331
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit344, unit292] using c398
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg0, unit237, unit293] using c446
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit176, unit175, unit232] using c182
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit181 : (z 181 = true) := by
    simpa [unit179, unit178] using c3218
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit294, unit236] using c440
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg1, unit238, unit294] using c496
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c126
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, unit181, unit237] using c488
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit238] using c481
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit229 : (z 229 = true) := by
    simpa [unit173, unit230, unit231] using c84
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit240, unit296, unit297] using c594
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, unit229] using c28
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit229] using c2834
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit241, unit297] using c646
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit243 : (z 243 = true) := by
    simpa [unit185, unit242, unit241] using c687
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit301 : (z 301 = true) := by
    simpa [neg0, unit299, unit243] using c743
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit282 : (z 282 = true) := by
    simpa [unit340, unit284, unit226] using c2735
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit281 : (z 281 = true) := by
    simpa [unit225, unit282, unit283] using c2686
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg1, unit244, unit300] using c796
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit338 : (z 338 = true) := by
    simpa [neg0, unit340, unit282] using c2693
  have unit280 : (z 280 = true) := by
    simpa [unit224, unit281, unit282] using c2636
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit247 : (z 247 = true) := by
    simpa [unit189, unit246, unit245] using c887
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit344, unit339] using c2647
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg1, unit280, unit338] using c2596
  have unit278 : (z 278 = true) := by
    simpa [unit222, unit279, unit280] using c2536
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit305 : (z 305 = true) := by
    simpa [neg1, unit303, unit247] using c943
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, unit247] using c931
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg0, unit279, unit337] using c2546
  have unit277 : (z 277 = true) := by
    simpa [unit221, unit278, unit279] using c2486
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit344, unit304] using c998
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit189] using c2958
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit333 : (z 333 = true) := by
    simpa [neg1, unit335, unit277] using c2443
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit334, unit278] using c2439
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, unit249, unit305] using c1046
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg0, unit276, unit334] using c2396
  have unit274 : (z 274 = true) := by
    simpa [unit218, unit275, unit276] using c2336
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit330 : (z 330 = true) := by
    simpa [neg1, unit332, unit274] using c2293
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit218, unit217, unit274] using c2282
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c2175
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit270 : (z 270 = true) := by
    simpa [unit328, unit272, unit214] using c2135
  have unit255 : (z 255 = true) := by
    simpa [unit197, unit254, unit253] using c1287
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit271] using c2132
  have unit326 : (z 326 = true) := by
    simpa [neg0, unit328, unit270] using c2093
  have unit313 : (z 313 = true) := by
    simpa [neg0, unit311, unit255] using c1343
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit253] using c3274
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, unit256] using c1381
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit326, unit270] using c2039
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit344, unit327] using c2047
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg1, unit256, unit312] using c1396
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit258 : (z 258 = true) := by
    simpa [unit200, unit257, unit256] using c1437
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit268] using c1982
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg1, unit268, unit326] using c1996
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit325, unit269] using c1989
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit259 : (z 259 = true) := by
    simpa [unit309, unit314, unit313, unit311, unit254, unit255, unit256, unit251] using c3282
  have unit316 : (z 316 = true) := by
    simpa [neg0, unit314, unit258] using c1493
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit259] using c1531
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit266 : (z 266 = true) := by
    simpa [unit210, unit267, unit268] using c1936
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit317 : (z 317 = true) := by
    simpa [neg1, unit315, unit259] using c1543
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c1576
  have unit265 : (z 265 = true) := by
    simpa [unit209, unit266, unit267] using c1886
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit203] using c1625
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit209, unit208, unit265] using c1832
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg0, unit261, unit317] using c1646
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  simpa [unit207, unit263, unit264, unit265] using c1786

theorem derive57_3415 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c340 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 234 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c3138 : (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg8] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg8, unit345] using c46
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, neg1] using c243
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg2, neg3] using c526
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg2] using c575
  have unit234 : (z 234 = true) := by
    simpa [neg6, neg1, neg0] using c237
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg8, neg0, unit288] using c196
  have unit235 : (z 235 = true) := by
    simpa [unit234, neg7, unit289] using c3222
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit293 : (z 293 = true) := by
    simpa [neg8, unit291, unit235] using c343
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit292, unit234] using c340
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit344, unit236, unit292] using c396
  have unit238 : (z 238 = true) := by
    simpa [neg4, neg5, unit236] using c437
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit296 : (z 296 = true) := by
    simpa [neg8, unit294, unit238] using c493
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, neg3, neg5] using c488
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit299 : (z 299 = true) := by
    simpa [neg8, unit297, unit241] using c643
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit345] using c3068
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  simpa [unit189, unit246, unit245, neg8, unit344] using c3138

theorem derive57_3416 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3415 : ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c236 : (z 176 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    : ¬ (z 233 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg7] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg7, unit345] using c46
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, neg0] using c243
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7] using c3415
  have unit290 : (z 290 = true) := by
    simpa [unit232, unit289, unit288] using c195
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg5, unit232, neg0] using c236
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, neg0] using c284
  have unit236 : (z 236 = true) := by
    simpa [unit234, neg0] using c3316
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  simpa [unit235, unit236, unit293, neg4] using c389

theorem derive57_3417 (z : ℕ → Bool)
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2681 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 226 = true))
    : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit281 : (z 281 = true) := by
    simpa [neg0, neg1] using c2634
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg4, neg0, neg1] using c2638
  have unit225 : (z 225 = true) := by
    simpa [neg3, neg1, unit281] using c2687
  have unit226 : (z 226 = true) := by
    simpa [unit225, neg2] using c2726
  simpa [unit224, unit225, neg1, unit226] using c2681

theorem derive57_3418 (z : ℕ → Bool)
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ (z 121 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit282 : (z 282 = true) := by
    simpa [neg8, neg3] using c2733
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg1, unit282] using c2636
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg9, unit281, neg8] using c2685
  have unit226 : (z 226 = true) := by
    simpa [unit225, neg0] using c2675
  have unit169 : (z 169 = true) := by
    simpa [unit225, unit226, neg2] using c2728
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg3, unit226, neg6] using c2780
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c2768
  have unit115 : (z 115 = true) := by
    simpa [unit171, unit170] using c2817
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit171, unit115, neg4] using c19
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c66
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit116, unit115, neg10] using c3325
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, neg7, neg10] using c173
  simpa [unit120, unit119, neg5] using c267

theorem derive57_3419 (z : ℕ → Bool)
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    : ¬ (z 226 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ (z 283 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg3, neg0, neg4] using c2780
  have unit225 : (z 225 = true) := by
    simpa [neg1, neg0] using c2676
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg7, unit225, neg2] using c2730
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c2767
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit170, unit171, neg4] using c2823
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit171] using c14
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c65
  simpa [unit116, unit117, neg6, neg5] using c123

theorem derive57_3420 (z : ℕ → Bool)
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg0, neg2, neg1] using c2824
  have unit116 : (z 116 = true) := by
    simpa [neg0, unit171] using c13
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg0, unit116, neg3] using c71
  simpa [unit117, unit116, neg4] using c118

theorem derive57_3421 (z : ℕ → Bool)
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c369 : (z 179 = true) ∨ (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 65 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    : (z 63 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 62 = true) ∨ (z 124 = true) ∨ (z 121 = true) ∨ (z 179 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg0, neg2] using c260
  have unit65 : (z 65 = true) := by
    simpa [unit64, neg0] using c309
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, neg1] using c365
  have unit123 : (z 123 = true) := by
    simpa [neg5, neg4, unit65] using c369
  simpa [unit66, neg3, unit123, neg1] using c421

theorem derive57_3422 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2882 : ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c3266 : (z 270 = true) ∨ ¬ (z 218 = true) ∨ (z 164 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 219 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c3267 : ¬ (z 272 = true) ∨ ¬ (z 270 = true) ∨ (z 329 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 333 = true) ∨ (z 277 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c3044 : (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c2993 : ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 219 = true) ∨ (z 275 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    : ¬ (z 276 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 277 = true) ∨ (z 164 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg10] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit231 : (z 231 = true) := by
    simpa [unit289, neg10, neg11] using c185
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg12, unit229, unit287] using c42
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit345 : (z 345 = true) := by
    simpa [neg12] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg12, unit345] using c46
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg12, unit344, unit345] using c2864
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg12, unit339, unit341] using c2743
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit174 : (z 174 = true) := by
    simpa [neg9, unit231, unit230] using c137
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, neg11] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, neg11, unit231] using c3239
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg3, unit335, unit334] using c2445
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg2, neg3, neg0] using c2387
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, neg0] using c2334
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit330, unit333, unit336, unit288, unit289, unit342, neg12, unit344, unit345] using c2882
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg12, unit327, unit329] using c2143
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit327, unit328] using c2092
  have unit270 : (z 270 = true) := by
    simpa [neg1, neg4, unit328, unit273, unit274, neg2] using c3266
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit270, unit329, unit273, unit274, unit333, neg3] using c3267
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit330, unit272, unit274] using c2235
  have unit321 : (z 321 = true) := by
    simpa [neg8, neg5, neg6, neg7, unit272, unit216, neg1, unit292, unit291, neg10, neg9, neg11, unit174, neg2, unit271, unit326, unit327, neg12, unit344, unit345] using c3044
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit216, unit271, unit326] using c2985
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit323, unit268, unit270, unit216, neg2, unit275, unit271, unit327] using c2993
  simpa [unit265, unit323, unit322, unit321] using c1845

theorem derive57_3423 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c3418 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ (z 121 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 175 = true))
    (c3419 : ¬ (z 226 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ (z 283 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c3420 : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c3421 : (z 63 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 62 = true) ∨ (z 124 = true) ∨ (z 121 = true) ∨ (z 179 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c2765 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 114 = true))
    (c2715 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 113 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c3256 : ¬ (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 166 = true) ∨ (z 167 = true) ∨ ¬ (z 111 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c3422 : ¬ (z 276 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 277 = true) ∨ (z 164 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 343 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    : (z 120 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 124 = true) ∨ (z 121 = true) ∨ ¬ (z 118 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 179 = true) ∨ ¬ (z 175 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg9] using c3227
  have unit231 : (z 231 = true) := by
    simpa [unit289, neg9, neg11] using c185
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : (z 174 = true) := by
    simpa [neg8, unit231, unit230] using c137
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, neg11] using c131
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, neg11, unit231] using c3239
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg12, unit229, unit287] using c42
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit345 : (z 345 = true) := by
    simpa [neg12] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg12, unit345] using c46
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg12, unit344, unit345] using c2864
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg12, unit339, unit341] using c2743
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit224 : (z 224 = true) := by
    simpa [unit280, unit227, unit284, unit172, neg6, unit228, neg7, unit283, unit339, neg11] using c3418
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit227, unit284, unit228, neg7, unit174, unit283] using c3419
  have unit170 : (z 170 = true) := by
    simpa [unit226, unit227, unit228] using c2778
  have unit115 : (z 115 = true) := by
    simpa [unit170, unit228, unit173, neg7] using c3420
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit115] using c2818
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit172, unit171] using c20
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit173, unit115] using c72
  have unit119 : (z 119 = true) := by
    simpa [neg7, neg11, unit117] using c174
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit227, unit171] using c2773
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit62 : (z 62 = true) := by
    simpa [neg0, unit119, neg7] using c221
  have unit122 : (z 122 = true) := by
    simpa [neg6, neg0] using c317
  have unit63 : (z 63 = true) := by
    simpa [unit122, unit62, neg5, neg6, neg10] using c3421
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit119, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg7, unit62] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit117, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit116, unit60] using c63
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit115, unit59] using c11
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit171, unit58] using c2815
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit170, unit114] using c2765
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit169, unit113] using c2715
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit226, unit112, unit170] using c2722
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit225, unit111, unit169] using c2672
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, unit225, unit224] using c2629
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit222, unit166, unit167, unit111] using c3256
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit164, unit222, unit221] using c2479
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit218, unit219, unit277, unit164, neg1, neg2, neg3, neg4, neg8, neg9, neg11, neg12] using c3422
  simpa [unit277, unit276, unit278] using c2433

theorem derive57_3424 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c3212 : ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c3015 : ¬ (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c3045 : ¬ (z 184 = true) ∨ (z 180 = true) ∨ (z 238 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c2940 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c3418 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ (z 121 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 175 = true))
    (c3419 : ¬ (z 226 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ (z 283 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c3420 : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c3423 : (z 120 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ (z 124 = true) ∨ (z 121 = true) ∨ ¬ (z 118 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 179 = true) ∨ ¬ (z 175 = true) ∨ (z 343 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    : (z 232 = true) ∨ (z 233 = true) ∨ (z 183 = true) ∨ (z 182 = true) ∨ (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit175 : (z 175 = true) := by
    simpa [neg7, neg8] using c225
  have unit231 : (z 231 = true) := by
    simpa [unit289, neg1, unit175] using c185
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg9, unit229, unit287] using c42
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit345 : (z 345 = true) := by
    simpa [neg9] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg9, unit345] using c46
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg9, unit344, unit345] using c2864
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg9, unit339, unit341] using c2743
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit184 : (z 184 = true) := by
    simpa [neg2, neg3] using c575
  have unit234 : (z 234 = true) := by
    simpa [neg1, neg0] using c233
  have unit174 : (z 174 = true) := by
    simpa [neg0, unit231, unit230] using c137
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg0, neg1, neg7, unit289, unit345] using c3212
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg8, neg1, unit234] using c286
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit292, unit234, neg1, unit175] using c3015
  have unit118 : (z 118 = true) := by
    simpa [neg7, unit175, unit174] using c179
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit345] using c3068
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, neg8, neg5] using c327
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg4, unit236, neg6] using c436
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit236] using c3018
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit238, neg4, neg3] using c477
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg2, unit239, unit240] using c586
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, neg4, unit238, neg2, unit242] using c3045
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, neg2, unit301, unit242] using c2915
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit246, unit186, unit304, unit245] using c2942
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit246, unit186, unit184, unit124, unit245, neg2, unit241, neg5, unit121] using c2940
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit303, unit245, unit247] using c885
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit224 : (z 224 = true) := by
    simpa [unit280, unit227, unit284, unit172, unit121, unit228, unit118, unit283, unit339, unit175] using c3418
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit227, unit284, unit228, unit118, unit174, unit283] using c3419
  have unit170 : (z 170 = true) := by
    simpa [unit226, unit227, unit228] using c2778
  have unit115 : (z 115 = true) := by
    simpa [unit170, unit228, unit173, unit118] using c3420
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit115] using c2818
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit172, unit171] using c20
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit173, unit115] using c72
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit175, unit117] using c174
  have unit120 : (z 120 = true) := by
    simpa [unit189, unit248, unit245, unit186, unit124, unit121, unit118, neg0, neg1, neg5, unit175, neg9] using c3423
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg7, unit118, unit120] using c222
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  have unit63 : (z 63 = true) := by
    simpa [unit121, unit120, unit119] using c271
  have unit66 : ¬ (z 66 = true) := by
    simpa [neg4, unit122, unit124] using c419
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit120] using c265
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  simpa [unit65, unit64, unit66] using c359

theorem derive57_3425 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c3416 : ¬ (z 233 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c3424 : (z 232 = true) ∨ (z 233 = true) ∨ (z 183 = true) ∨ (z 182 = true) ∨ (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    : (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit175 : (z 175 = true) := by
    simpa [neg5, neg6] using c225
  have unit345 : (z 345 = true) := by
    simpa [neg7] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg7, unit345] using c46
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg0, neg1] using c526
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg0, neg1, neg2, neg4, neg5, neg6, neg7] using c3416
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit233, unit175] using c185
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg7, unit229, unit287] using c42
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg7, unit344, unit345] using c2864
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg7, unit339, unit341] using c2743
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit183, neg0, neg2, neg3, neg4, neg5, neg6, neg7] using c3424
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg5, unit175, unit232] using c182
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c126
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, unit229] using c28
  have unit284 : (z 284 = true) := by
    simpa [unit228, unit285, unit229] using c2836
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  simpa [unit227, unit283, unit284, unit285] using c2786

theorem derive57_3426 (z : ℕ → Bool)
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    : ¬ (z 120 = true) ∨ (z 131 = true) ∨ (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) ∨ (z 121 = true) ∨ ¬ (z 124 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg12, neg9, neg0] using c222
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg10, neg0] using c318
  have unit63 : (z 63 = true) := by
    simpa [neg10, neg0, neg8] using c271
  have unit66 : (z 66 = true) := by
    simpa [unit122, neg5, neg11] using c420
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, neg0] using c265
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, neg5] using c415
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg7, unit69, neg6] using c572
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, neg4] using c565
  have unit129 : (z 129 = true) := by
    simpa [neg2, unit127] using c667
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit130 : (z 130 = true) := by
    simpa [neg3, neg2, unit72] using c719
  simpa [unit73, neg1, unit130, unit129] using c771

theorem derive57_3427 (z : ℕ → Bool)
    (c422 : (z 180 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c370 : (z 65 = true) ∨ (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 123 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true))
    (c571 : (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c621 : (z 70 = true) ∨ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true))
    : ¬ (z 122 = true) ∨ (z 128 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ (z 121 = true) ∨ ¬ (z 124 = true) ∨ (z 180 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit66 : ¬ (z 66 = true) := by
    simpa [neg7, neg0, neg6] using c422
  have unit65 : (z 65 = true) := by
    simpa [neg5, neg0, neg3] using c370
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c410
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c459
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, neg4] using c515
  have unit127 : (z 127 = true) := by
    simpa [unit69, neg2, neg4] using c571
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c560
  simpa [unit70, neg1, unit127, neg2] using c621

theorem derive57_3428 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c3418 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ (z 121 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 175 = true))
    (c3419 : ¬ (z 226 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ (z 283 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c3420 : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2519 : (z 222 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2882 : ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2900 : ¬ (z 220 = true) ∨ ¬ (z 293 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 222 = true) ∨ (z 219 = true) ∨ ¬ (z 273 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 274 = true) ∨ (z 330 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 120 = true) ∨ (z 232 = true) ∨ (z 288 = true) ∨ (z 233 = true) ∨ (z 289 = true) ∨ (z 121 = true) ∨ (z 292 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit286 : (z 286 = true) := by
    simpa [neg4] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [neg2, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [neg4, neg3, neg7] using c185
  have unit174 : (z 174 = true) := by
    simpa [neg1, unit231, unit230] using c137
  have unit118 : (z 118 = true) := by
    simpa [neg8, neg7, unit174] using c179
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, neg7] using c131
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, neg7, unit231] using c3239
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg9, unit229, unit287] using c42
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit345 : (z 345 = true) := by
    simpa [neg9] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg9, unit345] using c46
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg2, neg4, unit342, neg9, unit344, unit345] using c2864
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit224 : (z 224 = true) := by
    simpa [unit280, unit227, unit284, unit172, neg5, unit228, unit118, unit283, unit339, neg7] using c3418
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit227, unit284, unit228, unit118, unit174, unit283] using c3419
  have unit170 : (z 170 = true) := by
    simpa [unit226, unit227, unit228] using c2778
  have unit115 : (z 115 = true) := by
    simpa [unit170, unit228, unit173, unit118] using c3420
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit115] using c2818
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit172, unit171] using c20
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit173, unit115] using c72
  have unit119 : (z 119 = true) := by
    simpa [unit118, neg7, unit117] using c174
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit227, unit171] using c2773
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit293 : (z 293 = true) := by
    simpa [neg6, unit291] using c341
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg8, unit118, neg0] using c222
  have unit63 : (z 63 = true) := by
    simpa [neg5, neg0, unit119] using c271
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit59] using c5
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, unit114, unit171] using c2816
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, unit114] using c2760
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit168 : (z 168 = true) := by
    simpa [unit112, unit169, unit170] using c2720
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit225, unit111, unit169] using c2672
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, unit225, unit224] using c2629
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit164 : (z 164 = true) := by
    simpa [unit222, unit166, unit108] using c2519
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit220 : (z 220 = true) := by
    simpa [unit278, unit222, unit164] using c2477
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit330, unit333, unit336, neg2, neg4, unit342, neg9, unit344, unit345] using c2882
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg9, unit327, unit329] using c2143
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit327, unit328] using c2092
  simpa [unit220, unit293, neg6, neg3, neg1, neg7, unit174, unit173, unit172, unit227, unit226, unit167, unit221, unit228, unit222, unit219, unit273, unit271, unit326, unit327, unit274, unit330, neg9, unit344, unit345] using c2900

theorem derive57_3429 (z : ℕ → Bool)
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c2915 : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2916 : ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) ∨ ¬ (z 63 = true))
    (c3427 : ¬ (z 122 = true) ∨ (z 128 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ (z 121 = true) ∨ ¬ (z 124 = true) ∨ (z 180 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c3052 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c3050 : (z 244 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c3272 : ¬ (z 193 = true) ∨ ¬ (z 133 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true) ∨ (z 190 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2623 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true))
    (c2570 : (z 109 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1071 : (z 79 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true))
    (c3051 : (z 251 = true) ∨ ¬ (z 313 = true) ∨ (z 249 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c3049 : (z 249 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ (z 304 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2891 : ¬ (z 224 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ (z 222 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1269 : (z 197 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 83 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2319 : (z 218 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 104 = true))
    (c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true))
    (c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2866 : ¬ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 333 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c1498 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 314 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2016 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1610 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c2022 : (z 212 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1671 : (z 91 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1722 : (z 206 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1869 : (z 209 = true) ∨ (z 151 = true) ∨ (z 153 = true) ∨ ¬ (z 95 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    : (z 183 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 169 = true) ∨ (z 281 = true) ∨ ¬ (z 170 = true) ∨ (z 225 = true) ∨ ¬ (z 334 = true) ∨ (z 335 = true) ∨ ¬ (z 224 = true) ∨ (z 280 = true) ∨ (z 242 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 296 = true) ∨ (z 301 = true) ∨ (z 121 = true) ∨ (z 239 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit279 : (z 279 = true) := by
    simpa [neg12, neg6] using c2583
  have unit345 : (z 345 = true) := by
    simpa [neg22] using c3414
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg16, unit345] using c3068
  have unit302 : (z 302 = true) := by
    simpa [neg16, unit300] using c791
  have unit299 : (z 299 = true) := by
    simpa [unit300, neg16] using c741
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg21, neg20, neg19] using c481
  have unit240 : (z 240 = true) := by
    simpa [neg18, unit238] using c533
  have unit124 : (z 124 = true) := by
    simpa [neg21, neg20, neg19] using c478
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg22, unit345] using c46
  have unit125 : (z 125 = true) := by
    simpa [neg0, neg19, neg20] using c529
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, neg19] using c576
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg0, neg18, unit240] using c586
  have unit123 : (z 123 = true) := by
    simpa [unit124, neg20, unit125] using c473
  have unit126 : (z 126 = true) := by
    simpa [unit125, neg19, unit124] using c524
  have unit185 : (z 185 = true) := by
    simpa [unit184, neg0] using c625
  have unit243 : (z 243 = true) := by
    simpa [neg13, unit241] using c683
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit243, neg0, neg16, neg13] using c2915
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, neg16, unit302] using c844
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg19, neg0, neg20, neg21, neg1, neg17] using c2916
  have unit128 : (z 128 = true) := by
    simpa [neg1, unit126, unit123, unit125, neg17, unit124, neg21] using c3427
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, neg2, neg3] using c216
  have unit127 : (z 127 = true) := by
    simpa [unit128, neg19, neg21, neg0, neg18] using c3052
  have unit186 : (z 186 = true) := by
    simpa [neg13, unit184, unit128] using c677
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit184, unit126, unit128] using c622
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, neg2] using c160
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, unit127] using c674
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg0, unit125, unit127] using c572
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [unit299, unit300, unit186, unit245, neg15, neg22, unit344] using c3050
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c609
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit186, unit128] using c724
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit128] using c665
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, neg4] using c64
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit245, unit131, unit187] using c830
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, unit246, unit247] using c936
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, neg7] using c2766
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit308 : (z 308 = true) := by
    simpa [neg22, unit306, unit250] using c1093
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit168 : (z 168 = true) := by
    simpa [unit112, neg5, neg7] using c2720
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit133, unit249, unit191, unit190] using c3272
  have unit167 : (z 167 = true) := by
    simpa [unit111, unit168, neg5] using c2670
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit192 : (z 192 = true) := by
    simpa [unit248, unit190, unit134] using c977
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit223 : (z 223 = true) := by
    simpa [neg6, neg8, unit167] using c2627
  have unit166 : (z 166 = true) := by
    simpa [unit167, neg11, unit168] using c2623
  have unit165 : (z 165 = true) := by
    simpa [unit109, unit166, unit167] using c2570
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit194, unit80, unit136] using c1122
  have unit137 : (z 137 = true) := by
    simpa [unit79, unit136, unit135] using c1071
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit249, unit306, unit307, unit186, unit189, unit248, unit245] using c3051
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit249, unit252, unit251, unit304, unit307, unit186, unit189, unit248, unit245] using c3049
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg12, unit166, neg11] using c2580
  have unit164 : (z 164 = true) := by
    simpa [unit108, unit165, unit166] using c2520
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit164] using c2466
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit137] using c1115
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, neg12, unit279] using c2537
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg11, unit164, unit221, neg14, neg8, unit222] using c2891
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c2410
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c2359
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit163, unit221, unit220] using c2429
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, neg10, neg9] using c2445
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit139, unit83] using c1269
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, neg9] using c2392
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit162, unit104] using c2319
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit161] using c2316
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit197, unit141] using c1327
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit198, unit140] using c1324
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit216 : (z 216 = true) := by
    simpa [unit274, unit218, unit160] using c2277
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit103, unit104] using c2260
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit103] using c2209
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit256, unit198] using c1382
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit272 : (z 272 = true) := by
    simpa [unit330, unit274, unit216] using c2235
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit158] using c2166
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit87, unit86] using c1460
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit273, unit272, unit274, unit329, unit277, unit333] using c2866
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2110
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2059
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit345, unit314] using c1498
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit89 : (z 89 = true) := by
    simpa [unit88, unit87] using c1509
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit271, unit157, unit215] using c2130
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit155] using c2016
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c1960
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg22, unit259, unit315] using c1546
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit317, unit203, unit259] using c1588
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit88, unit89, unit146] using c1565
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c1909
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit261, unit147, unit203] using c1630
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit90, unit89] using c1610
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit212, unit98, unit156] using c2022
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit204] using c1676
  have unit92 : (z 92 = true) := by
    simpa [unit91, unit90] using c1659
  have unit149 : (z 149 = true) := by
    simpa [unit91, unit148, unit147] using c1671
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit154, unit212, unit211] using c1979
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit206, unit92, unit148] using c1722
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit151 : (z 151 = true) := by
    simpa [unit209, unit153, unit95] using c1869
  simpa [unit150, unit149, unit151] using c1768

theorem derive57_3430 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c3425 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3314 : (z 238 = true) ∨ (z 236 = true) ∨ (z 290 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c185 : (z 289 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c3212 : ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2913 : ¬ (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c3418 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ (z 121 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 175 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c3419 : ¬ (z 226 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ (z 283 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c3420 : (z 115 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 118 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c3428 : ¬ (z 120 = true) ∨ (z 232 = true) ∨ (z 288 = true) ∨ (z 233 = true) ∨ (z 289 = true) ∨ (z 121 = true) ∨ (z 292 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ (z 343 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c3429 : (z 183 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 169 = true) ∨ (z 281 = true) ∨ ¬ (z 170 = true) ∨ (z 225 = true) ∨ ¬ (z 334 = true) ∨ (z 335 = true) ∨ ¬ (z 224 = true) ∨ (z 280 = true) ∨ (z 242 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 296 = true) ∨ (z 301 = true) ∨ (z 121 = true) ∨ (z 239 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ (z 343 = true))
    (c2914 : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    : (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, neg3] using c276
  have unit175 : (z 175 = true) := by
    simpa [unit176, neg2] using c225
  have unit345 : (z 345 = true) := by
    simpa [neg4] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg4, unit345] using c46
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, neg3] using c376
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg3] using c3218
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180, neg0, neg1, unit176, neg2, neg4] using c3425
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, unit181, unit182] using c481
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit180, unit238, neg1] using c437
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, neg1] using c484
  have unit290 : (z 290 = true) := by
    simpa [unit238, unit236] using c3314
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, neg1] using c384
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, neg2, neg0] using c327
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit234, unit235, neg2] using c3222
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg2, unit235, unit234] using c287
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit233, unit175] using c185
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c234
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit232, unit233, unit176, unit289, unit345] using c3212
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit118 : (z 118 = true) := by
    simpa [unit176, unit175, unit174] using c179
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg4, unit229, unit287] using c42
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg4, unit344, unit345] using c2864
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit298, unit240, unit239, unit181] using c2913
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit224 : (z 224 = true) := by
    simpa [unit280, unit227, unit284, unit172, unit121, unit228, unit118, unit283, unit339, unit175] using c3418
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit227, unit284, unit228, unit118, unit174, unit283] using c3419
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit170 : (z 170 = true) := by
    simpa [unit226, unit227, unit228] using c2778
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit115 : (z 115 = true) := by
    simpa [unit170, unit228, unit173, unit118] using c3420
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit115] using c2818
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit227, unit171] using c2773
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit172, unit171] using c20
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit173, unit115] using c72
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit175, unit117] using c174
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit232, unit288, unit233, unit289, unit121, unit292, unit175, unit176, neg4] using c3428
  have unit62 : (z 62 = true) := by
    simpa [unit120, unit119, unit118] using c221
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c317
  have unit183 : (z 183 = true) := by
    simpa [unit122, unit62, unit119, unit116, unit169, unit281, unit170, unit225, unit334, unit335, unit224, unit280, unit242, unit228, unit296, unit301, unit121, unit239, unit182, unit181, unit180, neg4] using c3429
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit240, unit239, unit181, unit180, unit122] using c2914
  simpa [unit297, unit239, unit241, unit183] using c585

theorem derive57_3431 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3212 : ¬ (z 301 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true) ∨ ¬ (z 345 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c579 : (z 126 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    : (z 233 = true) ∨ (z 232 = true) ∨ (z 126 = true) ∨ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg9] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg9, unit345] using c46
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0] using c3227
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg6] using c283
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg1, neg0, neg8, unit289, unit345] using c3212
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg6, unit234] using c334
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit345] using c3068
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit238 : (z 238 = true) := by
    simpa [unit294, unit236, neg5] using c435
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, neg4, neg7] using c488
  have unit182 : (z 182 = true) := by
    simpa [neg4, unit238, neg5] using c482
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  have unit183 : (z 183 = true) := by
    simpa [neg3, unit182, neg4] using c529
  have unit184 : (z 184 = true) := by
    simpa [neg2, unit183, unit182] using c579
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  simpa [unit344, unit298, unit300, unit242] using c693

theorem derive57_3432 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3431 : (z 233 = true) ∨ (z 232 = true) ∨ (z 126 = true) ∨ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 343 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    : (z 232 = true) ∨ (z 126 = true) ∨ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg9] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg9, unit345] using c46
  have unit233 : (z 233 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg9] using c3431
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg8, neg5, unit233] using c287
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit236 : (z 236 = true) := by
    simpa [unit234, unit233] using c3316
  have unit290 : (z 290 = true) := by
    simpa [neg0, unit289, unit288] using c195
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg5, unit236, neg6] using c389
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  simpa [unit292, unit291, unit293] using c341

theorem derive57_3433 (z : ℕ → Bool)
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    : ¬ (z 233 = true) ∨ ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 176 = true) ∨ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg4, neg2, neg0] using c287
  simpa [neg3, unit234, neg0, neg1] using c237

theorem derive57_3434 (z : ℕ → Bool)
    (c3433 : ¬ (z 233 = true) ∨ ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 176 = true) ∨ (z 177 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    : ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c3433
  have unit234 : (z 234 = true) := by
    simpa [unit233, neg1] using c283
  simpa [unit233, neg0, unit234] using c234

theorem derive57_3435 (z : ℕ → Bool)
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3430 : (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c3434 : ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c3432 : (z 232 = true) ∨ (z 126 = true) ∨ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    : ¬ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg3, neg4] using c276
  have unit179 : (z 179 = true) := by
    simpa [neg2, neg3, neg4, neg5] using c3430
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg3, neg4, unit179] using c331
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit235, neg3, unit176] using c3434
  have unit121 : (z 121 = true) := by
    simpa [neg3, neg4, unit179] using c328
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg1, neg4, neg0] using c380
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg2, unit179] using c432
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit181] using c473
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  simpa [unit232, unit126, unit125, unit181, neg0, unit235, neg2, unit176, neg3, neg5] using c3432

theorem derive57_3436 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3430 : (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3435 : ¬ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c3221 : (z 291 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ (z 233 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 182 = true) ∨ (z 236 = true) ∨ (z 181 = true) ∨ ¬ (z 121 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    : (z 233 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit179 : (z 179 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3430
  have unit121 : (z 121 = true) := by
    simpa [neg2, neg3, unit179] using c328
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg2, neg3, unit179] using c331
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, neg3] using c276
  have unit234 : (z 234 = true) := by
    simpa [neg0, unit235] using c283
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit236, neg1, neg2, neg3, neg4] using c3435
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit122 : (z 122 = true) := by
    simpa [unit180, unit179, neg3] using c379
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, unit236, neg1] using c436
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit179, unit121] using c374
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, neg1] using c484
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  simpa [unit291, unit240, unit239, neg0, unit123, unit234, unit122, unit182, unit236, unit181, unit121, neg2, unit176] using c3221

theorem derive57_3437 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3430 : (z 179 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c3434 : ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    (c3436 : (z 233 = true) ∨ ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    : ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg1, neg2] using c276
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit179 : (z 179 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3430
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, neg2, unit179] using c331
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit235, neg1, unit176] using c3434
  have unit233 : (z 233 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3436
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg1, unit235, unit233] using c287
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit236 : (z 236 = true) := by
    simpa [unit234, unit233] using c3316
  have unit290 : (z 290 = true) := by
    simpa [unit232, unit289, unit288] using c195
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit236, neg0] using c389
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  simpa [unit292, unit291, unit293] using c341

theorem derive57_3438 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3437 : ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3434 : ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2444 : (z 277 = true) ∨ (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 335 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2394 : (z 276 = true) ∨ (z 332 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 334 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2340 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2094 : (z 270 = true) ∨ (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 328 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1648 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 317 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 179 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg1, neg2, neg3] using c3437
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg1, neg2] using c276
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, neg2, neg0] using c331
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit237] using c3216
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit237] using c383
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit235, neg1, unit176] using c3434
  have unit293 : (z 293 = true) := by
    simpa [unit235, unit237, neg0] using c385
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c283
  have unit180 : (z 180 = true) := by
    simpa [neg0, unit236, neg2] using c382
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit235, unit291, unit293] using c344
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c133
  have unit287 : (z 287 = true) := by
    simpa [unit231, unit288, unit289] using c144
  have unit295 : (z 295 = true) := by
    simpa [unit237, unit294, unit293] using c445
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit229, unit230] using c30
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, unit297, unit238] using c3150
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit285, unit284, unit341] using c2790
  have unit340 : (z 340 = true) := by
    simpa [unit344, unit342, unit284] using c2793
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, unit242, unit299] using c689
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit241, unit299] using c3091
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit345] using c3068
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit302 : (z 302 = true) := by
    simpa [unit244, unit301, unit300] using c795
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit302] using c839
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit333 : (z 333 = true) := by
    simpa [unit277, unit334, unit335] using c2444
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit332 : (z 332 = true) := by
    simpa [unit276, unit333, unit334] using c2394
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit276, unit275, unit332] using c2340
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit273, unit272, unit329] using c2190
  have unit328 : (z 328 = true) := by
    simpa [unit344, unit330, unit272] using c2193
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit251, unit306, neg3] using c3290
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit326 : (z 326 = true) := by
    simpa [unit270, unit327, unit328] using c2094
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit345, unit311] using c1348
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit256, unit257, unit314] using c1439
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit345, unit317] using c1648
  simpa [unit344, unit316, unit318, unit260] using c1593

theorem derive57_3439 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3434 : ¬ (z 232 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ (z 176 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2444 : (z 277 = true) ∨ (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 335 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2394 : (z 276 = true) ∨ (z 332 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 334 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2340 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2094 : (z 270 = true) ∨ (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 328 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1797 : (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 322 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    : (z 235 = true) ∨ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg4] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg4, unit345] using c46
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg1] using c3216
  have unit236 : (z 236 = true) := by
    simpa [neg0, neg1] using c383
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg3, neg2] using c3434
  have unit233 : (z 233 = true) := by
    simpa [unit234, neg0] using c283
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg1, unit236] using c434
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit239 : (z 239 = true) := by
    simpa [unit238, neg1] using c483
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c133
  have unit287 : (z 287 = true) := by
    simpa [unit231, unit288, unit289] using c144
  have unit290 : (z 290 = true) := by
    simpa [unit232, unit289, unit288] using c195
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit229, unit230] using c30
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit294 : (z 294 = true) := by
    simpa [unit344, unit292, unit236] using c393
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit285, unit284, unit341] using c2790
  have unit340 : (z 340 = true) := by
    simpa [unit344, unit342, unit284] using c2793
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit295 : (z 295 = true) := by
    simpa [neg1, unit294, unit293] using c445
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, unit242, unit299] using c689
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit241, unit299] using c3091
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit333 : (z 333 = true) := by
    simpa [unit277, unit334, unit335] using c2444
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit332 : (z 332 = true) := by
    simpa [unit276, unit333, unit334] using c2394
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit345] using c3068
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit276, unit275, unit332] using c2340
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit302 : (z 302 = true) := by
    simpa [unit244, unit301, unit300] using c795
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit302] using c839
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit273, unit272, unit329] using c2190
  have unit328 : (z 328 = true) := by
    simpa [unit344, unit330, unit272] using c2193
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit326 : (z 326 = true) := by
    simpa [unit270, unit327, unit328] using c2094
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit251, unit306, neg4] using c3290
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit345, unit322] using c1797
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit320] using c1740
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit345, unit311] using c1348
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c1633
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit316 : (z 316 = true) := by
    simpa [unit344, unit318, unit260] using c1593
  simpa [unit315, unit314, unit316] using c1492

theorem derive57_3440 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg0, neg2] using c284
  have unit292 : (z 292 = true) := by
    simpa [neg0, neg1, neg3] using c335
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  simpa [unit290, unit289, unit291] using c241

theorem derive57_3441 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3437 : ¬ (z 237 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c3438 : ¬ (z 179 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c3439 : (z 235 = true) ∨ (z 237 = true) ∨ (z 176 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c3440 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 178 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c340 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 234 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c236 : (z 176 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    : (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg2] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit345] using c46
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, neg1] using c276
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg0, neg1, neg2] using c3437
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, neg1, neg2] using c3438
  have unit235 : (z 235 = true) := by
    simpa [unit237, unit176, neg0, neg2] using c3439
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit179, unit237, unit235] using c387
  have unit234 : (z 234 = true) := by
    simpa [unit236, unit235, neg1] using c3440
  have unit233 : (z 233 = true) := by
    simpa [neg0, unit234, unit235] using c286
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit236, unit235, unit234] using c340
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit176, unit233, unit234] using c236
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  simpa [neg2, unit232, unit288, unit290] using c196

theorem derive57_3442 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    : (z 176 = true) ∨ (z 233 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg0, neg2] using c226
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg2, neg3] using c281
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg0] using c175
  have unit232 : (z 232 = true) := by
    simpa [neg1, unit234] using c233
  simpa [unit288, unit174, unit230, unit232] using c138

theorem derive57_3443 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c3205 : ¬ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 230 = true) ∨ (z 288 = true))
    (c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg0] using c134
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg0, neg1, unit230, unit288] using c3205
  simpa [unit175, neg2, neg0, unit231] using c187

theorem derive57_3444 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3441 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c3442 : (z 176 = true) ∨ (z 233 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 178 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c3409 : (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2681 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c2278 : (z 160 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3203 : ¬ (z 253 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c3393 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2247 : (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 331 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c3194 : (z 253 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c2074 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 155 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1279 : (z 140 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1924 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 152 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true))
    (c1579 : (z 146 = true) ∨ (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 202 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    : ¬ (z 235 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit177 : (z 177 = true) := by
    simpa [neg1, neg2] using c3441
  have unit345 : (z 345 = true) := by
    simpa [neg2] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit345] using c46
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, unit177, neg0] using c288
  have unit293 : (z 293 = true) := by
    simpa [neg2, unit291, neg0] using c343
  have unit179 : (z 179 = true) := by
    simpa [neg1, neg0, unit177] using c332
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit176 : (z 176 = true) := by
    simpa [unit233, unit177, neg1] using c3442
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit176, unit233] using c3443
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c233
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c183
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit292, neg1, unit234] using c338
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, neg0] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg2, unit229, unit287] using c42
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit232, unit174, unit176] using c180
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c176
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit296 : (z 296 = true) := by
    simpa [neg2, unit294, unit238] using c493
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg2, unit344, unit345] using c2864
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit233, unit175, unit177] using c230
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg2, unit339, unit341] using c2743
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c217
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit177] using c273
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  have unit123 : (z 123 = true) := by
    simpa [unit121, unit120] using c3409
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit180 : (z 180 = true) := by
    simpa [unit122, unit179, neg1] using c379
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit237, unit123, unit179] using c430
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit180] using c423
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit181, unit237, unit238] using c486
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit226 : (z 226 = true) := by
    simpa [unit170, unit227, unit228] using c2778
  have unit225 : (z 225 = true) := by
    simpa [unit169, unit226, unit227] using c2728
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit281 : (z 281 = true) := by
    simpa [unit339, unit283, unit225] using c2685
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit282, unit226] using c2681
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit184 : (z 184 = true) := by
    simpa [unit240, unit182, unit126] using c577
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit299 : (z 299 = true) := by
    simpa [neg2, unit297, unit241] using c643
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit241, unit183] using c632
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit222 : (z 222 = true) := by
    simpa [unit166, unit223, unit224] using c2578
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit242, unit184] using c682
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit186] using c723
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, unit279, unit278] using c2487
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit345] using c3068
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit188 : (z 188 = true) := by
    simpa [unit130, unit187, unit186] using c779
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, unit244, unit300] using c796
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit302, unit188, unit244] using c838
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit189] using c873
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit216 : (z 216 = true) := by
    simpa [unit160, unit217, unit218] using c2278
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit216] using c2224
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : (z 330 = true) := by
    simpa [neg2, unit332, unit274] using c2293
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit344, unit248, unit304] using c996
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit303, unit305, unit306, unit248, unit344] using c3203
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, unit247, unit248] using c986
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit191, unit247, unit307, unit306, unit248] using c3393
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c2168
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit158] using c2117
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit345, unit331] using c2247
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit191, unit135] using c1027
  have unit194 : (z 194 = true) := by
    simpa [unit136, unit193, unit192] using c1079
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit194, unit307, unit306, neg2] using c3194
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit213] using c2074
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit252, unit194] using c1182
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit197 : (z 197 = true) := by
    simpa [unit139, unit196, unit195] using c1229
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c2018
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit155] using c1967
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit198 : (z 198 = true) := by
    simpa [unit140, unit197, unit196] using c1279
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit254, unit198] using c1335
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit255, unit197] using c1332
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg2, unit268, unit326] using c1996
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit211, unit153] using c1927
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit314 : (z 314 = true) := by
    simpa [neg2, unit312, unit256] using c1393
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit256, unit198] using c1382
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit324, unit210, unit268] using c1938
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit154, unit153, unit210] using c1924
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit208 : (z 208 = true) := by
    simpa [unit152, unit209, unit210] using c1878
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit315, unit201, unit257] using c1488
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit201] using c1473
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg2, unit265, unit323] using c1846
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit266, unit208] using c1835
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c1518
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit321, unit207, unit265] using c1788
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit260, unit316, unit317] using c1594
  have unit204 : (z 204 = true) := by
    simpa [unit146, unit203, unit202] using c1579
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c1734
  simpa [unit318, unit260, unit262, unit204] using c1635

theorem derive57_3445 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    : (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit288 : (z 288 = true) := by
    simpa [neg2] using c3077
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, neg3, neg1] using c239
  simpa [neg0, unit290, neg2, unit288] using c195

theorem derive57_3446 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3445 : (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, neg2] using c243
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [neg0, unit289, neg2] using c3445
  have unit290 : (z 290 = true) := by
    simpa [neg1, unit232, neg0] using c238
  simpa [neg3, unit232, unit288, unit290] using c196

theorem derive57_3447 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3441 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c3444 : ¬ (z 235 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c3446 : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c3146 : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c3136 : ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 235 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 171 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c3135 : ¬ (z 227 = true) ∨ (z 291 = true) ∨ (z 290 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true) ∨ (z 226 = true) ∨ ¬ (z 229 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ (z 344 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    : ¬ (z 237 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg4] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg4, unit345] using c46
  have unit177 : (z 177 = true) := by
    simpa [neg3, neg4] using c3441
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg3, neg4] using c3444
  have unit233 : (z 233 = true) := by
    simpa [unit291, unit235, unit177] using c285
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit175 : (z 175 = true) := by
    simpa [neg2, unit233, unit177] using c231
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg1, neg2] using c181
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg1] using c134
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg2, unit233, neg4] using c3446
  have unit236 : (z 236 = true) := by
    simpa [unit234, unit233] using c3316
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit234, unit233, neg1] using c240
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit344, unit236, unit292] using c396
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit236, unit235, unit177] using c3146
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit234, neg2, neg3] using c280
  have unit179 : (z 179 = true) := by
    simpa [unit235, unit236, neg0] using c386
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg0, unit238, unit235, unit234, unit177, neg2, unit173] using c3136
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, unit177, unit179] using c330
  have unit227 : (z 227 = true) := by
    simpa [unit171, unit228, unit172] using c2828
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit291, unit290, unit233, neg4, neg1, unit231, unit229, unit285, unit230, unit344] using c3135
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, neg2] using c224
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit115 : (z 115 = true) := by
    simpa [unit171, unit170] using c2817
  simpa [unit117, unit116, unit173, unit115] using c72

theorem derive57_3448 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3441 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c3444 : ¬ (z 235 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3446 : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c3447 : ¬ (z 237 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c3147 : ¬ (z 178 = true) ∨ (z 179 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c3135 : ¬ (z 227 = true) ∨ (z 291 = true) ∨ (z 290 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true) ∨ (z 226 = true) ∨ ¬ (z 229 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ (z 344 = true))
    (c2731 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 227 = true))
    (c2735 : (z 340 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c3133 : ¬ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 284 = true) ∨ ¬ (z 287 = true) ∨ (z 344 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit177 : (z 177 = true) := by
    simpa [neg2, neg3] using c3441
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg2, neg3] using c3444
  have unit233 : (z 233 = true) := by
    simpa [unit291, unit235, unit177] using c285
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg1, unit233, neg3] using c3446
  have unit175 : (z 175 = true) := by
    simpa [neg1, unit233, unit177] using c231
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg0] using c134
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit234, unit233, neg0] using c240
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg0, neg1] using c181
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, unit342, unit341] using c2795
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit340, unit341] using c2742
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3447
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit293, unit235, unit237] using c385
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg2, unit179, unit234, unit177, neg1, unit175, unit172] using c3147
  have unit227 : (z 227 = true) := by
    simpa [unit171, unit228, unit172] using c2828
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit291, unit290, unit233, neg3, neg0, unit231, unit229, unit285, unit230, unit344] using c3135
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit283, unit227] using c2731
  have unit282 : (z 282 = true) := by
    simpa [unit340, unit284, unit226] using c2735
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit339, unit225, unit283] using c2688
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit281, unit339, unit338] using c2645
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  simpa [unit283, unit282, unit335, unit336, unit281, unit284, unit287, unit344, unit289] using c3133
