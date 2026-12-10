import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_3354 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    : (z 261 = true) ∨ (z 262 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit260 : (z 260 = true) := by
    simpa [neg0, neg1] using c291
  have unit259 : (z 259 = true) := by
    simpa [unit308, neg0, neg3] using c243
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg4, neg3, unit260] using c240
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, neg3] using c184
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg2] using c38
  simpa [unit207, unit257, unit258, unit259] using c144

theorem derive51_3355 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c3326 : (z 204 = true) ∨ (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c3335 : ¬ (z 211 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c3342 : ¬ (z 213 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true) ∨ (z 205 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3351 : (z 264 = true) ∨ (z 304 = true) ∨ (z 205 = true) ∨ (z 252 = true) ∨ (z 255 = true))
    (c2493 : (z 308 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 254 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c3354 : (z 261 = true) ∨ (z 262 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true))
    (c295 : (z 210 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit254 : (z 254 = true) := by
    simpa [neg2, neg3] using c2533
  have unit206 : (z 206 = true) := by
    simpa [neg3, neg2] using c29
  have unit204 : (z 204 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3326
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit204, unit206, neg3] using c3335
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit204, unit206, neg3] using c3342
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit213] using c383
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c334
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c283
  have unit264 : (z 264 = true) := by
    simpa [neg0, neg3, neg1, neg2] using c3351
  have unit306 : (z 306 = true) := by
    simpa [unit308, neg0, unit254] using c2493
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit308, unit212, unit264] using c396
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit306, unit209, unit210] using c3354
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit262, unit261] using c295
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit308, unit209, unit261] using c246
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c191
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  simpa [unit308, unit206, unit256, unit258] using c94

theorem derive51_3356 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c3321 : (z 307 = true))
    (c3352 : ¬ (z 308 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c3355 : (z 304 = true) ∨ (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c3345 : (z 260 = true) ∨ ¬ (z 259 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3347 : (z 261 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2881 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ (z 264 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2340 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2190 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 247 = true))
    (c3060 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 308 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2094 : (z 246 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3281 : ¬ (z 296 = true) ∨ ¬ (z 298 = true) ∨ (z 247 = true) ∨ (z 242 = true) ∨ (z 309 = true))
    (c2040 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 244 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c745 : (z 219 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c1890 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1847 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 293 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c1794 : (z 240 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c1740 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1045 : (z 225 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1547 : (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 287 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1494 : (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 286 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    : (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit254 : (z 254 = true) := by
    simpa [neg1, neg2] using c2533
  have unit206 : (z 206 = true) := by
    simpa [neg2, neg1] using c29
  have unit304 : (z 304 = true) := by
    simpa [neg0, neg1, neg2] using c3355
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit308, unit254, unit304] using c2496
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, unit304, unit254] using c2439
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2, unit306] using c3107
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit306] using c37
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit251 : (z 251 = true) := by
    simpa [neg0, unit253] using c2383
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit309, unit257, unit259] using c146
  have unit303 : (z 303 = true) := by
    simpa [unit253, unit304, unit305] using c2444
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit260 : (z 260 = true) := by
    simpa [unit259] using c3345
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, unit206] using c134
  have unit302 : (z 302 = true) := by
    simpa [neg0, unit303, unit304] using c2394
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261] using c3347
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit260] using c239
  have unit265 : (z 265 = true) := by
    simpa [unit208, unit259] using c2886
  have unit264 : (z 264 = true) := by
    simpa [unit262, unit263, unit208, unit259] using c2881
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg0, unit251, unit302] using c2340
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit309, unit263, unit265] using c446
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit307, unit264] using c498
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit298 : (z 298 = true) := by
    simpa [unit308, unit300, unit248] using c2193
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit249, unit248, unit299] using c2190
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit208, unit209, unit215, unit261, unit259, unit308] using c3060
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit308, unit215, unit265] using c546
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit266] using c539
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit307, unit299] using c2147
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit270 : (z 270 = true) := by
    simpa [unit308, unit268, unit218] using c693
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : (z 296 = true) := by
    simpa [unit246, unit297, unit298] using c2094
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit269] using c689
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit242 : (z 242 = true) := by
    simpa [unit296, unit298, unit247, unit309] using c3281
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit246, unit245, unit296] using c2040
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit271 : (z 271 = true) := by
    simpa [unit219, unit270, unit269] using c745
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit292 : (z 292 = true) := by
    simpa [unit308, unit294, unit242] using c1893
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit272 : (z 272 = true) := by
    simpa [unit220, unit271, unit270] using c795
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit308, unit221, unit271] using c846
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit243, unit242, unit293] using c1890
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit307, unit293] using c1847
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit220, unit221, unit272] using c839
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit290 : (z 290 = true) := by
    simpa [unit240, unit291, unit292] using c1794
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit223, unit224, unit275] using c989
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit240, unit239, unit290] using c1740
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit276 : (z 276 = true) := by
    simpa [unit308, unit274, unit224] using c993
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit277 : (z 277 = true) := by
    simpa [unit225, unit276, unit275] using c1045
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit278 : (z 278 = true) := by
    simpa [unit226, unit277, unit276] using c1095
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit308, unit227, unit277] using c1146
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit226, unit227, unit278] using c1139
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit286 : (z 286 = true) := by
    simpa [unit308, unit288, unit236] using c1593
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit237, unit236, unit287] using c1590
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit307, unit287] using c1547
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit282 : (z 282 = true) := by
    simpa [unit308, unit280, unit230] using c1293
  have unit284 : (z 284 = true) := by
    simpa [unit234, unit285, unit286] using c1494
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit308, unit233, unit285] using c1446
  simpa [unit283, unit282, unit284] using c1392

theorem derive51_3357 (z : ℕ → Bool)
    (c3107 : (z 205 = true) ∨ ¬ (z 256 = true) ∨ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    : (z 306 = true) ∨ (z 305 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2, neg0] using c3107
  simpa [neg0, neg1, unit256] using c2541

theorem derive51_3358 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c3321 : (z 307 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c3356 : (z 252 = true) ∨ (z 255 = true) ∨ (z 205 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2490 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 253 = true))
    (c3357 : (z 306 = true) ∨ (z 305 = true) ∨ (z 205 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2544 : (z 255 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 256 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c91 : (z 308 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 206 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3347 : (z 261 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2286 : (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3354 : (z 261 = true) ∨ (z 262 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2038 : (z 296 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2835 : (z 293 = true) ∨ (z 295 = true) ∨ (z 291 = true) ∨ ¬ (z 242 = true) ∨ (z 308 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2826 : ¬ (z 240 = true) ∨ (z 237 = true) ∨ (z 190 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 239 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c2819 : (z 236 = true) ∨ (z 186 = true) ∨ ¬ (z 239 = true) ∨ (z 187 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1547 : (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 287 = true))
    (c2822 : ¬ (z 287 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 282 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2942 : ¬ (z 230 = true) ∨ ¬ (z 279 = true) ∨ (z 283 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c947 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 275 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c939 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 224 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c889 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 223 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c685 : (z 269 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true))
    : (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa [neg1, neg0] using c29
  have unit254 : (z 254 = true) := by
    simpa [neg0, neg1] using c2533
  have unit252 : (z 252 = true) := by
    simpa [neg0, neg1] using c3356
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit254] using c2434
  have unit203 : (z 203 = true) := by
    simpa [neg0, unit254, unit253] using c2487
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg0, unit254, unit253] using c2490
  have unit306 : (z 306 = true) := by
    simpa [unit305, neg1] using c3357
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit308, unit254, unit306] using c2496
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, unit305, unit306] using c2544
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, unit252] using c2393
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit304, unit252, unit254] using c2438
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit308, unit256, unit206] using c91
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit306] using c38
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c2426
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit254] using c2481
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit209 : (z 209 = true) := by
    simpa [unit206, unit259] using c3059
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit201, unit200, unit251] using c2332
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit204, unit203] using c2526
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit302, unit252] using c2339
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261] using c3347
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit155 : (z 155 = true) := by
    simpa [neg1, unit206, unit207] using c84
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, unit206] using c79
  have unit249 : (z 249 = true) := by
    simpa [unit199, unit250, unit251] using c2286
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit210 : (z 210 = true) := by
    simpa [unit261, unit262, unit306, unit209] using c3354
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c126
  have unit248 : (z 248 = true) := by
    simpa [unit198, unit249, unit250] using c2236
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit298 : (z 298 = true) := by
    simpa [unit308, unit300, unit248] using c2193
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit299, unit249] using c2189
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, unit197] using c3292
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit307, unit299] using c2147
  have unit245 : (z 245 = true) := by
    simpa [unit195, unit246, unit247] using c2086
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit309, unit246, unit298] using c2096
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit296, unit194, unit246] using c2038
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit291 : (z 291 = true) := by
    simpa [unit293, unit295, unit242, unit308] using c2835
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit192, unit191, unit242] using c1882
  have unit240 : (z 240 = true) := by
    simpa [unit190, unit241, unit242] using c1836
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : (z 290 = true) := by
    simpa [unit309, unit292, unit240] using c1793
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, unit239] using c1732
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit237 : (z 237 = true) := by
    simpa [unit240, unit190, unit290, unit239] using c2826
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit287 : (z 287 = true) := by
    simpa [unit309, unit289, unit237] using c1643
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit239, unit187] using c2819
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit236] using c1582
  have unit286 : (z 286 = true) := by
    simpa [unit308, unit288, unit236] using c1593
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit287, unit237] using c1589
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit307, unit287] using c1547
  have unit282 : (z 282 = true) := by
    simpa [unit287, unit237, unit286, unit236, unit309, unit308, unit307] using c2822
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit286, unit236] using c1539
  have unit233 : (z 233 = true) := by
    simpa [unit183, unit234, unit235] using c1486
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit233] using c1432
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, unit286] using c1496
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit308, unit233, unit285] using c1446
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit284, unit182, unit234] using c1438
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c1325
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit308, unit230, unit282] using c1296
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit231, unit179] using c1285
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit230] using c1282
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c1226
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit228 : (z 228 = true) := by
    simpa [unit178, unit229, unit230] using c1236
  have unit227 : (z 227 = true) := by
    simpa [unit177, unit228, unit229] using c1186
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c1175
  have unit278 : (z 278 = true) := by
    simpa [unit309, unit280, unit228] using c1193
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit308, unit227, unit279] using c1146
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit227] using c1132
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit278, unit228] using c1139
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit211 : (z 211 = true) := by
    simpa [unit159, unit210, unit209] using c287
  have unit224 : (z 224 = true) := by
    simpa [unit230, unit279, unit283, unit228, unit282, unit278, unit277, unit309] using c2942
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c1092
  have unit225 : (z 225 = true) := by
    simpa [unit175, unit226, unit227] using c1086
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c1076
  have unit212 : (z 212 = true) := by
    simpa [unit160, unit211, unit210] using c337
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit263, unit211] using c390
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c1041
  have unit274 : (z 274 = true) := by
    simpa [unit308, unit276, unit224] using c993
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c1025
  have unit264 : (z 264 = true) := by
    simpa [unit308, unit262, unit212] using c393
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit275, unit225] using c989
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit307, unit275] using c947
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit224] using c982
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit274, unit224] using c939
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit172, unit173] using c926
  have unit215 : (z 215 = true) := by
    simpa [unit163, unit214, unit213] using c487
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit273, unit223] using c889
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit309, unit222, unit274] using c896
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit172] using c875
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, unit164, unit214] using c538
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit215] using c531
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit308, unit221, unit273] using c846
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit272, unit170, unit222] using c838
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c791
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit270, unit218] using c740
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  simpa [unit269, unit217, unit219, unit167] using c685

theorem derive51_3360 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c3358 : (z 255 = true) ∨ (z 205 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c81 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c3346 : (z 260 = true) ∨ (z 261 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c3348 : ¬ (z 262 = true) ∨ (z 263 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    : ¬ (z 256 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit255 : (z 255 = true) := by
    simpa [neg1] using c3358
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg1, unit255] using c30
  have unit207 : (z 207 = true) := by
    simpa [unit206, neg1] using c81
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0] using c2558
  have unit257 : (z 257 = true) := by
    simpa [neg0] using c3112
  have unit258 : (z 258 = true) := by
    simpa [unit206, unit257, neg0] using c93
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit206, unit207, unit258] using c139
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit261 : (z 261 = true) := by
    simpa [unit260] using c3346
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit262 : (z 262 = true) := by
    simpa [unit309, unit260, unit210] using c293
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit218 : (z 218 = true) := by
    simpa [unit262] using c2895
  have unit263 : (z 263 = true) := by
    simpa [unit262] using c3348
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit264 : (z 264 = true) := by
    simpa [unit212, unit263, unit262] using c395
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, unit264] using c439
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  simpa [unit215, unit216, unit267, unit217] using c589

theorem derive51_3361 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c81 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c3360 : ¬ (z 256 = true) ∨ (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c3345 : (z 260 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c545 : (z 215 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    : (z 206 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit207 : (z 207 = true) := by
    simpa [neg0, neg1] using c81
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c3360
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit259] using c2744
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit260 : (z 260 = true) := by
    simpa [unit259] using c3345
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, unit207, unit258] using c139
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit265 : (z 265 = true) := by
    simpa [unit208, unit259] using c2886
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit261 : (z 261 = true) := by
    simpa [unit209, unit260, unit259] using c245
  have unit266 : (z 266 = true) := by
    simpa [unit209, unit259, unit258, unit265] using c2723
  have unit264 : (z 264 = true) := by
    simpa [unit265] using c3350
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit261] using c289
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit264, unit265] using c444
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, unit264] using c439
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit267 : (z 267 = true) := by
    simpa [unit215, unit266, unit265] using c545
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  simpa [unit215, unit216, unit267, unit217] using c589

theorem derive51_3362 (z : ℕ → Bool)
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c3361 : (z 206 = true) ∨ (z 205 = true))
    : ¬ (z 255 = true) ∨ (z 205 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg1, neg0] using c30
  simpa [unit206, neg1] using c3361

theorem derive51_3363 (z : ℕ → Bool)
    (c3358 : (z 255 = true) ∨ (z 205 = true))
    (c3362 : ¬ (z 255 = true) ∨ (z 205 = true))
    : (z 205 = true) := by
  by_contra negated
  have unit255 : (z 255 = true) := by
    simpa [negated] using c3358
  simpa [unit255, negated] using c3362

theorem derive51_3364 (z : ℕ → Bool)
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 208 = true) ∨ (z 207 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, neg1, neg0] using c189
  simpa [neg1, unit209, neg0] using c2745

theorem derive51_3365 (z : ℕ → Bool)
    (c133 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c3364 : ¬ (z 259 = true) ∨ ¬ (z 208 = true) ∨ (z 207 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    : (z 207 = true) ∨ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit208 : (z 208 = true) := by
    simpa [neg0, neg1] using c133
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit208, neg0] using c3364
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : (z 258 = true) := by
    simpa [neg1, unit257, unit256] using c93
  simpa [neg0, unit259, unit258, unit257] using c145

theorem derive51_3366 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c3365 : (z 207 = true) ∨ (z 206 = true))
    : (z 206 = true) := by
  by_contra negated
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit207 : ¬ (z 207 = true) := by
    simpa [negated, unit205] using c82
  simpa [unit207, negated] using c3365

theorem derive51_3367 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3321 : (z 307 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c2667 : ¬ (z 208 = true) ∨ ¬ (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3347 : (z 261 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3067 : (z 209 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true))
    (c3092 : ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) ∨ (z 214 = true) ∨ (z 308 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c798 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 270 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1847 : (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 293 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1786 : (z 189 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true))
    (c1085 : (z 277 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1736 : (z 188 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    : (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, neg1] using c138
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg0, neg1] using c234
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg2, unit260] using c244
  have unit157 : (z 157 = true) := by
    simpa [neg0, neg1, unit207] using c187
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg1, neg0, unit207, unit206, unit205, unit258] using c2671
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg1, neg0, unit207, unit206, unit258] using c2667
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg0] using c283
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261] using c3347
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c126
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, neg1] using c181
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit155] using c21
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit210, unit160] using c335
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit253 : (z 253 = true) := by
    simpa [unit203, unit254, unit255] using c2486
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit264 : (z 264 = true) := by
    simpa [unit308, unit262, unit212] using c393
  have unit213 : (z 213 = true) := by
    simpa [neg0, unit212, unit260, neg2] using c3067
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit262, neg0, unit260, neg2, unit308] using c3092
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit202, unit253] using c2432
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, unit202, unit254] using c2438
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit253] using c2384
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit265, unit163, unit213] using c488
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, unit214] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit199, unit250] using c2282
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit249 : (z 249 = true) := by
    simpa [unit301, unit251, unit199] using c2285
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit248 : (z 248 = true) := by
    simpa [unit198, unit249, unit250] using c2236
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  have unit218 : (z 218 = true) := by
    simpa [unit268, unit216, unit166] using c635
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit247 : (z 247 = true) := by
    simpa [unit197, unit248, unit249] using c2186
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit219 : (z 219 = true) := by
    simpa [unit167, unit218, unit217] using c687
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit298, unit196, unit248] using c2138
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit307, unit270] using c798
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, unit297, unit296] using c2045
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit308, unit221, unit271] using c846
  have unit222 : (z 222 = true) := by
    simpa [unit170, unit221, unit220] using c837
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit244] using c1982
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit223 : (z 223 = true) := by
    simpa [unit171, unit222, unit221] using c887
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit171, unit172, unit223] using c931
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit241 : (z 241 = true) := by
    simpa [unit191, unit242, unit243] using c1886
  have unit292 : (z 292 = true) := by
    simpa [unit308, unit294, unit242] using c1893
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit307, unit293] using c1847
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit239 : (z 239 = true) := by
    simpa [unit189, unit240, unit241] using c1786
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit174, unit175, unit226] using c1081
  have unit227 : (z 227 = true) := by
    simpa [unit277, unit225, unit175] using c1085
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit238 : (z 238 = true) := by
    simpa [unit188, unit239, unit240] using c1736
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit228 : (z 228 = true) := by
    simpa [unit176, unit227, unit226] using c1137
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit238] using c1682
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit289, unit187, unit239] using c1688
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit309, unit228, unit278] using c1196
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit280, unit178, unit228] using c1238
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit230, unit229] using c1284
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit236, unit184] using c1535
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit284 : (z 284 = true) := by
    simpa [unit309, unit286, unit234] using c1493
  simpa [unit283, unit282, unit284] using c1392

theorem derive51_3368 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3321 : (z 307 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c3367 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ (z 259 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c3349 : (z 263 = true) ∨ (z 264 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2332 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2286 : (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2236 : (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    (c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c681 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 168 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c737 : (z 168 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c831 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 171 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2828 : ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1240 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 228 = true))
    : ¬ (z 208 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [neg1] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg1, unit258] using c191
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit258, unit206, neg0] using c138
  have unit209 : (z 209 = true) := by
    simpa [neg0, neg1] using c3367
  have unit261 : (z 261 = true) := by
    simpa [unit308, neg1, unit209] using c243
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg1, unit207, unit209] using c188
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit260, neg0] using c240
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c125
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit261, unit209] using c290
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, unit209] using c231
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit206] using c80
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit154, unit155] using c22
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit154] using c2525
  have unit264 : (z 264 = true) := by
    simpa [unit263] using c3349
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit263, unit161, unit211] using c388
  have unit212 : (z 212 = true) := by
    simpa [unit160, unit211, unit210] using c337
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit204, unit254] using c2732
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit254] using c2482
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, unit263, unit264] using c444
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit201, unit200, unit251] using c2332
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit267 : (z 267 = true) := by
    simpa [unit308, unit265, unit215] using c543
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit249 : (z 249 = true) := by
    simpa [unit199, unit250, unit251] using c2286
  have unit216 : (z 216 = true) := by
    simpa [unit266, unit214, unit164] using c535
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit215] using c531
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit248 : (z 248 = true) := by
    simpa [unit198, unit249, unit250] using c2236
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit268 : (z 268 = true) := by
    simpa [unit309, unit266, unit216] using c593
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit267, unit215] using c590
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit248] using c2182
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit299, unit249] using c2189
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit307, unit267] using c648
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit268, unit216] using c640
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit166, unit167, unit218] using c681
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, unit197] using c3292
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit245 : (z 245 = true) := by
    simpa [unit195, unit246, unit247] using c2086
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit195, unit194, unit245] using c2032
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit220 : (z 220 = true) := by
    simpa [unit168, unit219, unit218] using c737
  have unit221 : (z 221 = true) := by
    simpa [unit169, unit220, unit219] using c787
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit169, unit170, unit221] using c831
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit224 : (z 224 = true) := by
    simpa [unit172, unit223, unit222] using c937
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit282 : (z 282 = true) := by
    simpa [unit239, unit242, unit301, unit302, unit251, unit252, unit309, unit308, unit307] using c2828
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit172, unit173, unit224] using c981
  have unit276 : (z 276 = true) := by
    simpa [unit308, unit274, unit224] using c993
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit226, unit176] using c1135
  have unit280 : (z 280 = true) := by
    simpa [unit309, unit278, unit228] using c1193
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit308, unit280, unit282] using c1296
  simpa [unit230, unit229, unit280, unit228] using c1240

theorem derive51_3369 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3321 : (z 307 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c3067 : (z 209 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true))
    (c3092 : ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 260 = true) ∨ (z 259 = true) ∨ (z 214 = true) ∨ (z 308 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c3074 : ¬ (z 210 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 213 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c637 : (z 166 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c738 : (z 270 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c2286 : (z 199 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c3291 : (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 249 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1040 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1087 : (z 175 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1193 : (z 309 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1997 : (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 296 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1248 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 279 = true))
    (c1240 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 228 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3032 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2768 : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1485 : (z 285 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2814 : ¬ (z 189 = true) ∨ (z 190 = true) ∨ (z 237 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    : ¬ (z 264 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [neg1] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg1, unit258] using c191
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1] using c3368
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg1, unit260] using c244
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit263, neg0] using c394
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit212] using c334
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit262, unit210, unit212] using c338
  have unit213 : (z 213 = true) := by
    simpa [unit209, unit212, unit260, neg1] using c3067
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit262, unit209, unit260, neg1, unit308] using c3092
  have unit159 : (z 159 = true) := by
    simpa [unit209, unit210, unit211] using c286
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit210, unit211, unit212, unit262, unit209, unit213] using c3074
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit210] using c282
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, neg0] using c492
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c226
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit215 : (z 215 = true) := by
    simpa [unit163, unit214, unit213] using c487
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit207] using c132
  have unit216 : (z 216 = true) := by
    simpa [unit164, unit215, unit214] using c537
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit216] using c581
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c74
  have unit268 : (z 268 = true) := by
    simpa [unit309, unit266, unit216] using c593
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit267, unit215] using c590
  have unit218 : (z 218 = true) := by
    simpa [unit166, unit217, unit216] using c637
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit154, unit204, unit255] using c2532
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit307, unit267] using c648
  have unit219 : (z 219 = true) := by
    simpa [unit167, unit218, unit217] using c687
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit308, unit218, unit268] using c696
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit253 : (z 253 = true) := by
    simpa [unit203, unit254, unit255] using c2486
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit270, unit168, unit218] using c738
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, unit219] using c731
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c2425
  have unit252 : (z 252 = true) := by
    simpa [unit202, unit253, unit254] using c2436
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit220, unit219] using c784
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit220] using c833
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, unit252] using c2393
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit202, unit201, unit252] using c2382
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c825
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit302, unit252] using c2339
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit223 : (z 223 = true) := by
    simpa [unit273, unit221, unit171] using c885
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit171, unit222] using c881
  have unit249 : (z 249 = true) := by
    simpa [unit199, unit250, unit251] using c2286
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit224 : (z 224 = true) := by
    simpa [unit172, unit223, unit222] using c937
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit200, unit202, unit249] using c3291
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit300, unit198, unit250] using c2238
  have unit276 : (z 276 = true) := by
    simpa [unit308, unit274, unit224] using c993
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit309, unit225, unit275] using c1046
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit276, unit224] using c1040
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit173, unit174, unit225] using c1031
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit227 : (z 227 = true) := by
    simpa [unit175, unit226, unit225] using c1087
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit245 : (z 245 = true) := by
    simpa [unit297, unit247, unit195] using c2085
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit196, unit195, unit246] using c2082
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit228 : (z 228 = true) := by
    simpa [unit176, unit227, unit226] using c1137
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit280 : (z 280 = true) := by
    simpa [unit309, unit278, unit228] using c1193
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit228] using c1181
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c1226
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit307, unit296] using c1997
  have unit243 : (z 243 = true) := by
    simpa [unit193, unit244, unit245] using c1986
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit307, unit279] using c1248
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit280, unit228] using c1240
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c1275
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, unit243] using c1932
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit308, unit230, unit280] using c1296
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit281, unit229] using c1290
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit282, unit180, unit230] using c1338
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit231] using c1331
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit244, unit195] using c3032
  have unit241 : (z 241 = true) := by
    simpa [unit191, unit242, unit243] using c1886
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c1384
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c1376
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit240 : (z 240 = true) := by
    simpa [unit190, unit241, unit242] using c1836
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit282] using c1391
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c1433
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit282, unit233, unit281] using c2768
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c1425
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : (z 290 = true) := by
    simpa [unit309, unit292, unit240] using c1793
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit309, unit234, unit284] using c1496
  have unit235 : (z 235 = true) := by
    simpa [unit285, unit233, unit183] using c1485
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit237 : (z 237 = true) := by
    simpa [unit189, unit190, unit240, unit239] using c2814
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit237] using c1584
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  simpa [unit308, unit286, unit288, unit236] using c1593

theorem derive51_3370 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c332 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2666 : ¬ (z 210 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 201 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c682 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 166 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2840 : ¬ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 308 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c1987 : (z 193 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2955 : (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 242 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1027 : (z 225 = true) ∨ (z 173 = true) ∨ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1023 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 124 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1085 : (z 277 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1835 : (z 292 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c2606 : (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true))
    (c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1793 : (z 309 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1184 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1180 : (z 228 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2921 : ¬ (z 239 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ (z 308 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    : ¬ (z 211 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg1] using c3369
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit256 : (z 256 = true) := by
    simpa [neg1] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg1, unit258] using c191
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1] using c3368
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit159 : (z 159 = true) := by
    simpa [unit209, unit210, neg0] using c286
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, neg0] using c384
  have unit214 : (z 214 = true) := by
    simpa [unit212, neg0] using c3093
  have unit160 : (z 160 = true) := by
    simpa [unit212, neg0, unit210] using c337
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit210, unit160] using c281
  have unit161 : (z 161 = true) := by
    simpa [unit160, neg0, unit159] using c332
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit208, unit156, unit158] using c180
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c176
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit209, unit157, unit159] using c230
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c167
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit156] using c124
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit201 : (z 201 = true) := by
    simpa [unit210, unit160, unit159, unit204, unit209, unit207, unit255, unit206] using c2666
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c66
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit162 : (z 162 = true) := by
    simpa [unit110, unit161, unit160] using c379
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, unit201, unit203] using c2430
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit203, unit153] using c2473
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit213, unit111, unit161] using c430
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, unit213, unit214] using c486
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit201] using c2374
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, unit214] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit166 : (z 166 = true) := by
    simpa [unit216, unit164, unit114] using c577
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit217, unit165] using c632
  have unit218 : (z 218 = true) := by
    simpa [unit268, unit216, unit166] using c635
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit197 : (z 197 = true) := by
    simpa [unit249, unit199, unit147] using c2227
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit218, unit166] using c682
  have unit270 : (z 270 = true) := by
    simpa [unit308, unit268, unit218] using c693
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit247 : (z 247 = true) := by
    simpa [unit299, unit249, unit197] using c2185
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit248, unit198] using c2181
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit298, unit196, unit248] using c2138
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit271, unit169, unit219] using c788
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit297, unit298, unit248, unit308] using c2840
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit246, unit144, unit196] using c2080
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit171] using c873
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit222, unit120, unit170] using c880
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c918
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit172, unit222, unit223] using c936
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit193, unit245, unit244] using c1987
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit245] using c2955
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit175 : (z 175 = true) := by
    simpa [unit225, unit173, unit123] using c1027
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit174] using c1023
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit190 : (z 190 = true) := by
    simpa [unit140, unit191, unit192] using c1878
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit227 : (z 227 = true) := by
    simpa [unit277, unit225, unit175] using c1085
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit240 : (z 240 = true) := by
    simpa [unit292, unit242, unit190] using c1835
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit176, unit226] using c1138
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit227, unit175] using c1132
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit124, unit177] using c2606
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit127] using c1167
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : (z 290 = true) := by
    simpa [unit309, unit292, unit240] using c1793
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit227] using c1184
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit228, unit126, unit176] using c1180
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit239, unit291, unit192, unit241, unit242, unit308] using c2921
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit290, unit240] using c1739
  have unit282 : (z 282 = true) := by
    simpa [unit308, unit280, unit230] using c1293
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c1226
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit179, unit229, unit230] using c1286
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit285] using c1441
  simpa [unit283, unit282, unit284] using c1392

theorem derive51_3371 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3321 : (z 307 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c682 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 166 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c867 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c923 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 122 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1029 : (z 123 = true) ∨ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true))
    (c1017 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1073 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 125 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1227 : (z 229 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 127 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1317 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1340 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1440 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2138 : (z 298 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c2840 : ¬ (z 295 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 308 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    : ¬ (z 218 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [neg3] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg3, unit258] using c191
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg3] using c3368
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg3] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg3] using c3370
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit213, neg1] using c436
  have unit163 : (z 163 = true) := by
    simpa [neg2, neg1, unit213] using c487
  have unit164 : (z 164 = true) := by
    simpa [unit163, neg1, unit162] using c482
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit213, unit163] using c431
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg2, neg1] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg2] using c583
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg2, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg3, unit260] using c244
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit270 : (z 270 = true) := by
    simpa [unit308, unit268, neg0] using c693
  have unit166 : (z 166 = true) := by
    simpa [unit216, unit217, neg0] using c636
  have unit219 : (z 219 = true) := by
    simpa [neg0, unit269, unit217] using c690
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit216, unit164, unit166] using c580
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit166] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit217, unit165] using c632
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, neg0] using c740
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit309, unit219, unit269] using c746
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg2, unit163, unit165] using c530
  have unit168 : (z 168 = true) := by
    simpa [unit167, neg0, unit166] using c682
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c517
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit114, unit115, unit166] using c623
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit163] using c474
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit271, unit169, unit219] using c788
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c418
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit160 : (z 160 = true) := by
    simpa [unit110, unit161, unit162] using c378
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit169] using c773
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c276
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit162, unit212, unit160, unit159] using c2628
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c818
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit157] using c174
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c867
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit172] using c923
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit222, unit172] using c935
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit174 : (z 174 = true) := by
    simpa [unit122, unit173, unit172] using c979
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c968
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, unit154] using c20
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit175 : (z 175 = true) := by
    simpa [unit123, unit174, unit173] using c1029
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c1017
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit151 : (z 151 = true) := by
    simpa [unit153, unit103] using c2735
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit226, unit124, unit174] using c1080
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit175] using c1073
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit279 : (z 279 = true) := by
    simpa [unit308, unit277, unit227] using c1143
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit176, unit226, unit227] using c1136
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c1167
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit282 : (z 282 = true) := by
    simpa [unit308, unit280, unit230] using c1293
  have unit179 : (z 179 = true) := by
    simpa [unit229, unit177, unit127] using c1227
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit178] using c1223
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c1268
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c2284
  have unit198 : (z 198 = true) := by
    simpa [unit250, unit200, unit148] using c2277
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit231 : (z 231 = true) := by
    simpa [unit281, unit229, unit179] using c1285
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit230, unit178] using c1282
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c1317
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit197 : (z 197 = true) := by
    simpa [unit147, unit198, unit199] using c2228
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit283 : (z 283 = true) := by
    simpa [unit309, unit281, unit231] using c1343
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit282, unit230] using c1340
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit231, unit179] using c1332
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit247 : (z 247 = true) := by
    simpa [unit299, unit249, unit197] using c2185
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit248, unit198] using c2181
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit307, unit282] using c1398
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit283, unit231] using c1390
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit284, unit232] using c1440
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit232, unit180] using c1382
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit233, unit181] using c1432
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit181] using c1373
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit298, unit196, unit248] using c2138
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit308, unit233, unit283] using c1446
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit309, unit234, unit284] using c1496
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit285, unit183, unit233] using c1488
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit234, unit182] using c1482
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c1418
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c1467
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit297, unit298, unit248, unit308] using c2840
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit193 : (z 193 = true) := by
    simpa [unit143, unit194, unit195] using c2028
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit285] using c1541
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c1534
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit235, unit133, unit183] using c1530
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c1583
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c1576
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit309, unit237, unit287] using c1646
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c1625
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit186, unit236, unit237] using c1636
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit289, unit187, unit237] using c1688
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c1733
  simpa [unit292, unit190, unit240, unit242] using c1838

theorem derive51_3373 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    : ¬ (z 201 = true) ∨ (z 200 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, neg0, unit203] using c2430
  have unit150 : (z 150 = true) := by
    simpa [neg1, neg0, unit202] using c2378
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit151] using c2467
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit152, unit153, unit204] using c2523
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit153] using c14
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit156] using c123
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit158 : (z 158 = true) := by
    simpa [unit106, unit157, unit156] using c179
  simpa [unit107, unit159, unit158, unit157] using c229

theorem derive51_3374 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    : ¬ (z 158 = true) ∨ ¬ (z 151 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2] using c3370
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit208, unit156, neg0] using c180
  have unit107 : (z 107 = true) := by
    simpa [unit159, neg0, unit157] using c229
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit155] using c72
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  simpa [unit153, unit152, unit203, neg1] using c2474

theorem derive51_3375 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c579 : (z 114 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    : ¬ (z 160 = true) ∨ (z 166 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [neg5] using c2557
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg5, unit258] using c191
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg5] using c3368
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg5] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg5] using c3370
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit161 : (z 161 = true) := by
    simpa [neg4, unit213, neg3] using c431
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg5, unit260] using c244
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit212, neg0, neg4] using c380
  have unit109 : (z 109 = true) := by
    simpa [unit159, neg0, unit161] using c328
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, neg3] using c473
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit165 : (z 165 = true) := by
    simpa [unit113, neg2, neg3] using c529
  simpa [unit114, neg1, unit165, neg2] using c579

theorem derive51_3376 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c3295 : (z 249 = true) ∨ (z 247 = true) ∨ ¬ (z 250 = true))
    (c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c3292 : (z 196 = true) ∨ (z 194 = true) ∨ ¬ (z 197 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1778 : (z 138 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1724 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1574 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 133 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1577 : (z 236 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 134 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1528 : (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    : (z 249 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 143 = true) ∨ (z 144 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 250 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [neg8] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg8] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg8, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg8, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg8] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg0, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg7] using c2234
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg7] using c3295
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit248, neg5, neg6] using c2180
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, unit248, unit247] using c2137
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, neg4] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit196, neg4] using c3292
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg3, neg2, unit194] using c2024
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, neg2] using c2027
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, neg2] using c1968
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit293 : (z 293 = true) := by
    simpa [unit309, unit295, unit243] using c1943
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit191] using c1874
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1818
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit188 : (z 188 = true) := by
    simpa [unit138, unit189, unit190] using c1778
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit138, unit137, unit188] using c1724
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit135, unit134, unit185] using c1574
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit184 : (z 184 = true) := by
    simpa [unit236, unit186, unit134] using c1577
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit133, unit134] using c1518
  have unit183 : (z 183 = true) := by
    simpa [unit133, unit184, unit185] using c1528
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit133] using c1467
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit183, unit235] using c1488
  simpa [unit233, unit131, neg1, unit183] using c1430

theorem derive51_3377 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c3371 : ¬ (z 218 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c3375 : ¬ (z 160 = true) ∨ (z 166 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true) ∨ (z 259 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c2659 : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c3374 : ¬ (z 158 = true) ∨ ¬ (z 151 = true) ∨ (z 259 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c3373 : ¬ (z 201 = true) ∨ (z 200 = true) ∨ (z 259 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2607 : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1179 : (z 126 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c3376 : (z 249 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 143 = true) ∨ (z 144 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 250 = true) ∨ (z 259 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2] using c3369
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg1, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit213, neg0] using c436
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg1, neg0] using c534
  have unit163 : (z 163 = true) := by
    simpa [neg1, neg0, unit213] using c487
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg1] using c583
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit213, unit163] using c431
  have unit164 : (z 164 = true) := by
    simpa [unit163, neg0, unit162] using c482
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg0, neg1, neg2] using c3371
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, unit216, unit218] using c635
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, unit217] using c684
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit166, unit164, unit163, unit162, neg2] using c3375
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c275
  have unit110 : (z 110 = true) := by
    simpa [unit160, unit161, unit162] using c378
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit158, unit156, unit208, unit159] using c2659
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit158, neg2] using c3374
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit201 : (z 201 = true) := by
    simpa [unit151, unit202, unit203] using c2428
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit200 : (z 200 = true) := by
    simpa [unit201, neg2] using c3373
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit252, unit200, unit202] using c2380
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, unit201] using c2331
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg1, unit113, unit163] using c530
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit112, unit113, unit164] using c523
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit168 : (z 168 = true) := by
    simpa [unit218, unit166, unit116] using c677
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit167] using c673
  have unit197 : (z 197 = true) := by
    simpa [unit147, unit198, unit199] using c2228
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit169 : (z 169 = true) := by
    simpa [unit117, unit168, unit167] using c729
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit170] using c823
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit173] using c973
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c1018
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c1067
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit175, unit125] using c1127
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit176] using c1123
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit124, unit176, unit177] using c2607
  have unit178 : (z 178 = true) := by
    simpa [unit126, unit177, unit176] using c1179
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit229, unit177] using c1232
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit230, unit178] using c1282
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit179] using c1273
  have unit181 : (z 181 = true) := by
    simpa [unit129, unit180, unit179] using c1329
  have unit249 : (z 249 = true) := by
    simpa [unit181, unit143, unit144, unit197, unit146, unit198, unit250, neg2] using c3376
  simpa [unit301, unit199, unit249, unit251] using c2288

theorem derive51_3378 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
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
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2309 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2415 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 101 = true))
    (c3003 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ (z 98 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2170 : (z 95 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2638 : ¬ (z 108 = true) ∨ (z 109 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 100 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c374 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 109 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1969 : (z 193 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 91 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c2835 : (z 293 = true) ∨ (z 295 = true) ∨ (z 291 = true) ∨ ¬ (z 242 = true) ∨ (z 308 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2919 : ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ ¬ (z 219 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c619 : (z 166 = true) ∨ (z 114 = true) ∨ (z 116 = true) ∨ ¬ (z 64 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1672 : (z 187 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1666 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 84 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c2832 : (z 237 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1610 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c2831 : (z 295 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1516 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 81 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1519 : (z 184 = true) ∨ (z 132 = true) ∨ (z 134 = true) ∨ ¬ (z 82 = true))
    (c1460 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1470 : (z 81 = true) ∨ (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 133 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c922 : (z 172 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c1477 : (z 234 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 132 = true))
    (c1420 : (z 80 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c1409 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c1009 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1372 : (z 181 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2947 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 223 = true) ∨ (z 221 = true) ∨ (z 274 = true) ∨ (z 224 = true))
    (c1069 : (z 175 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 73 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3377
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg1, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, neg1, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit148 : (z 148 = true) := by
    simpa [unit200, unit199, neg0] using c2279
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, neg0] using c2176
  have unit147 : (z 147 = true) := by
    simpa [unit197, neg0, unit199] using c2228
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit199, unit147] using c2274
  have unit146 : (z 146 = true) := by
    simpa [unit147, neg0, unit148] using c2223
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit200, unit148, unit150] using c2322
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit201, unit149, unit151] using c2372
  have unit97 : (z 97 = true) := by
    simpa [unit98, unit99] using c2309
  have unit100 : (z 100 = true) := by
    simpa [unit99, unit98] using c2359
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit99, unit100, unit151] using c2415
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit98] using c3003
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, unit103, unit106] using c2676
  have unit145 : (z 145 = true) := by
    simpa [unit95, unit146, unit147] using c2170
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  have unit108 : (z 108 = true) := by
    simpa [unit56, unit107, unit106] using c221
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit196, unit94, unit146] using c2122
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit158, unit107, unit106, unit105, unit153, unit100] using c2638
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, unit196, unit195] using c2079
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit161 : (z 161 = true) := by
    simpa [unit211, unit159, unit109] using c327
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit159, unit107, unit109] using c272
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit160, unit108] using c324
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit161, unit109] using c374
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit141 : (z 141 = true) := by
    simpa [unit193, unit143, unit91] using c1969
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, unit58, unit109] using c315
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit112 : (z 112 = true) := by
    simpa [unit60, unit111, unit110] using c421
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c409
  have unit291 : (z 291 = true) := by
    simpa [unit293, unit295, unit242, unit308] using c2835
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit163, unit61, unit111] using c472
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit112] using c465
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit113, unit163, unit164] using c528
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c510
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg1, unit216] using c586
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, neg1] using c2636
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1709
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit221, unit165, unit219, unit270, unit162, unit214, unit218] using c2919
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit116 : (z 116 = true) := by
    simpa [unit166, unit114, unit64] using c619
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit187, unit85, unit137] using c1672
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit86, unit85, unit136] using c1666
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit168 : (z 168 = true) := by
    simpa [unit218, unit166, unit116] using c677
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit167, unit115] using c674
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit168, unit116] using c724
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit237, unit288, unit289, unit293, unit240, unit239, unit242, unit300, unit301, unit309, unit308] using c2832
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit293, unit237, unit240, unit294] using c3196
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit135, unit187, unit186] using c1629
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1618
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit84, unit85] using c1610
  have unit220 : (z 220 = true) := by
    simpa [unit270, unit218, unit168] using c735
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, unit286] using c1493
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit295, unit236, unit187, unit293, unit240, unit241, unit242, unit300, unit301, unit309, unit308] using c2831
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c1567
  have unit82 : (z 82 = true) := by
    simpa [unit83, unit84] using c1559
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit83, unit82, unit133] using c1516
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit221, unit119, unit169] using c830
  have unit121 : (z 121 = true) := by
    simpa [unit69, unit120, unit119] using c871
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit132 : (z 132 = true) := by
    simpa [unit184, unit134, unit82] using c1519
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit81, unit82] using c1460
  have unit131 : (z 131 = true) := by
    simpa [unit81, unit132, unit133] using c1470
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit274, unit222, unit224] using c935
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit172, unit70, unit120] using c922
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit121] using c915
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c960
  have unit182 : (z 182 = true) := by
    simpa [unit234, unit184, unit132] using c1477
  have unit130 : (z 130 = true) := by
    simpa [unit80, unit131, unit132] using c1420
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit81] using c1409
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit233, unit131, unit183] using c1430
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit122, unit172, unit173] using c978
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c968
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c1009
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit181, unit79, unit131] using c1372
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit223, unit221, unit274, unit224] using c2947
  have unit125 : (z 125 = true) := by
    simpa [unit175, unit123, unit73] using c1069
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c1325
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit129, unit130] using c1318
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit175, unit125] using c1127
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit179] using c1226
  simpa [unit128, unit180, unit179, unit178] using c1279

theorem derive51_3379 (z : ℕ → Bool)
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3321 : (z 307 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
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
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2761 : ¬ (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ ¬ (z 98 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2798 : ¬ (z 145 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2365 : (z 98 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 100 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c419 : (z 162 = true) ∨ (z 110 = true) ∨ (z 112 = true) ∨ ¬ (z 60 = true))
    (c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2834 : ¬ (z 291 = true) ∨ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c524 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 112 = true))
    (c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2832 : (z 237 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2919 : ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ ¬ (z 219 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c2831 : (z 295 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1520 : (z 82 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true))
    (c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true))
    (c719 : (z 168 = true) ∨ (z 116 = true) ∨ (z 118 = true) ∨ ¬ (z 66 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1472 : (z 183 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1466 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 80 = true))
    (c1410 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c771 : (z 67 = true) ∨ (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 117 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c821 : (z 68 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c1359 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true))
    (c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1316 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 77 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c959 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1319 : (z 180 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 78 = true))
    (c1260 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1022 : (z 174 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1220 : (z 76 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    (c1173 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 127 = true))
    : ¬ (z 145 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg4] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg4] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg4, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg4] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg4] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg3, neg4] using c3377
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg3, neg4] using c3378
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit242 : (z 242 = true) := by
    simpa [unit196, neg2, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, neg2] using c2268
  have unit99 : (z 99 = true) := by
    simpa [unit149, unit150, unit151] using c2370
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, neg3, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit195 : (z 195 = true) := by
    simpa [unit247, unit197, neg0] using c2127
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg0, unit197, neg2, unit148] using c2761
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit197, neg0, neg2] using c2172
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg0, neg2, unit148, unit197] using c2798
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit144 : (z 144 = true) := by
    simpa [unit194, unit195, unit196] using c2078
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit98, unit99, unit150] using c2365
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c2259
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, neg0] using c2073
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit100, unit99] using c2410
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit100] using c2459
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit101, unit102, unit153] using c2515
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit52, unit102] using c6
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit52] using c57
  have unit142 : (z 142 = true) := by
    simpa [unit92, unit143, unit144] using c2020
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, unit105] using c115
  have unit141 : (z 141 = true) := by
    simpa [unit91, unit142, unit143] using c1970
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit55, unit54] using c160
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit55] using c209
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit108 : (z 108 = true) := by
    simpa [unit56, unit107, unit106] using c221
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit159, unit57, unit107] using c272
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit56, unit57, unit108] using c265
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit52, unit102, unit105, unit108] using c2791
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, unit159, unit160] using c328
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c359
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit112 : (z 112 = true) := by
    simpa [unit162, unit110, unit60] using c419
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, unit111] using c415
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit109, neg3, unit162] using c2637
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit162, unit112] using c477
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit163, unit111] using c474
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c460
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit282 : (z 282 = true) := by
    simpa [unit291, unit239, unit242, unit300, unit301, unit309, unit308, unit307] using c2834
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg3, unit216] using c586
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, neg3] using c2636
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit164, unit112] using c524
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c509
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit237, unit288, unit289, unit293, unit240, unit239, unit242, unit300, unit301, unit309, unit308] using c2832
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit293, unit237, unit240, unit294] using c3196
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit85, unit84, unit135] using c1616
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit221, unit165, unit219, unit270, unit162, unit214, unit218] using c2919
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit165, unit63, unit113] using c572
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit114] using c565
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit307, unit282] using c1398
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, unit286] using c1493
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit295, unit236, unit187, unit293, unit240, unit241, unit242, unit300, unit301, unit309, unit308] using c2831
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit83, unit84] using c1560
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c610
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c659
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit132 : (z 132 = true) := by
    simpa [unit82, unit133, unit134] using c1520
  have unit81 : (z 81 = true) := by
    simpa [unit82, unit83] using c1509
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit116, unit166, unit167] using c678
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit117] using c715
  have unit118 : (z 118 = true) := by
    simpa [unit168, unit116, unit66] using c719
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c760
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit183, unit81, unit133] using c1472
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit82, unit81, unit132] using c1466
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit80, unit81] using c1410
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, unit218, unit219] using c736
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c726
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit119 : (z 119 = true) := by
    simpa [unit67, unit118, unit117] using c771
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c809
  have unit120 : (z 120 = true) := by
    simpa [unit68, unit119, unit118] using c821
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit131, unit132] using c1418
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit131, unit183, unit182] using c1429
  have unit78 : (z 78 = true) := by
    simpa [unit79, unit80] using c1359
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit220] using c833
  have unit171 : (z 171 = true) := by
    simpa [unit221, unit169, unit119] using c827
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit120] using c865
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit129 : (z 129 = true) := by
    simpa [unit130, unit131] using c1367
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit79, unit78, unit129] using c1316
  have unit223 : (z 223 = true) := by
    simpa [unit273, unit221, unit171] using c885
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit122 : (z 122 = true) := by
    simpa [unit70, unit121, unit120] using c921
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c910
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c959
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit231, neg1] using c1285
  have unit128 : (z 128 = true) := by
    simpa [unit180, unit130, unit78] using c1319
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit77, unit78] using c1260
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit174, unit72, unit122] using c1022
  have unit178 : (z 178 = true) := by
    simpa [unit230, unit180, unit128] using c1277
  have unit127 : (z 127 = true) := by
    simpa [unit128, neg1, unit129] using c1273
  have unit126 : (z 126 = true) := by
    simpa [unit76, unit127, unit128] using c1220
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit229, neg1] using c1231
  simpa [unit125, unit126, unit177, unit127] using c1173

theorem derive51_3380 (z : ℕ → Bool)
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    : (z 98 = true) ∨ (z 96 = true) ∨ ¬ (z 99 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg0, neg2] using c2310
  simpa [unit97, neg1, neg0] using c2259

theorem derive51_3381 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2771 : (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2941 : ¬ (z 284 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ ¬ (z 300 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    : (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 224 = true) ∨ (z 277 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 282 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg0, neg3, neg1] using c1036
  have unit283 : (z 283 = true) := by
    simpa [neg0, neg6, neg1, neg2, neg4, neg3, unit309] using c2771
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, neg1] using c1084
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit307, neg6] using c1398
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  simpa [unit284, unit228, neg5, neg7, neg6, neg8, neg9, neg10, neg11, neg2, neg4, neg12, unit309, unit308] using c2941

theorem derive51_3382 (z : ℕ → Bool)
    (c370 : (z 59 = true) ∨ (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 111 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true))
    (c416 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 59 = true))
    (c570 : (z 63 = true) ∨ (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 115 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c566 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 62 = true))
    (c616 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 63 = true))
    (c666 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 64 = true))
    (c722 : (z 168 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c716 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 65 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c922 : (z 172 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c870 : (z 69 = true) ∨ (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 121 = true))
    (c866 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 68 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    : ¬ (z 111 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 114 = true) ∨ (z 172 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true) ∨ (z 119 = true) ∨ (z 168 = true) ∨ (z 112 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit59 : (z 59 = true) := by
    simpa [neg11, neg10, neg0] using c370
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg9, neg0] using c468
  have unit60 : (z 60 = true) := by
    simpa [neg9, neg0, neg10] using c421
  have unit61 : (z 61 = true) := by
    simpa [unit60, neg0, unit59] using c416
  have unit63 : (z 63 = true) := by
    simpa [unit113, neg3, neg6] using c570
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit63] using c510
  have unit64 : (z 64 = true) := by
    simpa [unit63, neg3, unit62] using c566
  have unit65 : (z 65 = true) := by
    simpa [unit64, neg6, unit63] using c616
  have unit66 : (z 66 = true) := by
    simpa [unit65, neg5, unit64] using c666
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg8, unit66, neg5] using c722
  have unit67 : (z 67 = true) := by
    simpa [unit66, neg2, unit65] using c716
  have unit120 : (z 120 = true) := by
    simpa [neg7, unit118] using c817
  have unit121 : (z 121 = true) := by
    simpa [unit120, neg1] using c918
  have unit70 : ¬ (z 70 = true) := by
    simpa [neg4, unit120, neg1] using c922
  have unit69 : (z 69 = true) := by
    simpa [neg7, unit120, unit121] using c870
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit70, unit69, unit120] using c866
  simpa [unit68, unit67, unit69] using c810

theorem derive51_3383 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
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
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2828 : ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c2657 : (z 161 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2919 : ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ ¬ (z 219 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2638 : ¬ (z 108 = true) ∨ (z 109 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 100 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c2630 : ¬ (z 164 = true) ∨ (z 165 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 162 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2933 : ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 166 = true) ∨ (z 112 = true) ∨ (z 161 = true) ∨ (z 109 = true) ∨ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2775 : ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c3381 : (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 224 = true) ∨ (z 277 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 282 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c3382 : ¬ (z 111 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 114 = true) ∨ (z 172 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true) ∨ (z 119 = true) ∨ (z 168 = true) ∨ (z 112 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true))
    (c369 : (z 161 = true) ∨ (z 109 = true) ∨ (z 111 = true) ∨ ¬ (z 59 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2640 : ¬ (z 115 = true) ∨ (z 59 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true))
    : ¬ (z 163 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 100 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg6] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg6] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg6, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg6, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg6] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg6] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg5, neg6] using c3377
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg5, neg6] using c3378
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
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg3, unit243, neg4] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg4] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg4] using c2762
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit282 : (z 282 = true) := by
    simpa [unit239, neg4, unit301, unit302, unit251, unit252, unit309, unit308, unit307] using c2828
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg5, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, neg5, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, neg0] using c426
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit211, unit159, unit161] using c327
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit161, unit271, unit270, unit218, unit159, unit214, unit162, neg5] using c2657
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg0, unit109, neg5, unit162] using c2637
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg5, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, neg5] using c2636
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit221, unit165, unit219, unit270, unit162, unit214, unit218] using c2919
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit158, unit107, unit106, unit105, unit153, neg2] using c2638
  have unit56 : (z 56 = true) := by
    simpa [unit108, unit107, unit106] using c221
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit55 : (z 55 = true) := by
    simpa [neg1, unit56] using c160
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, neg0, unit110, unit109, unit57, unit162] using c2630
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit214, unit162, unit164] using c477
  have unit166 : (z 166 = true) := by
    simpa [unit164, neg0] using c2750
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit164, unit165, unit218, unit214, unit162] using c2648
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, unit218, unit219] using c736
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit220] using c833
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit168, unit166, unit112, unit161, unit109, unit224, unit221, unit165, unit217] using c2933
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit273, unit221, unit223] using c885
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit282, unit171, unit225, unit277, unit276, unit224, unit220, unit168, unit309] using c2775
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c725
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit221, unit169, unit171] using c827
  have unit115 : (z 115 = true) := by
    simpa [unit165, unit166, unit167] using c628
  have unit116 : (z 116 = true) := by
    simpa [unit168, unit167, unit166] using c679
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit171, unit170] using c876
  have unit114 : (z 114 = true) := by
    simpa [unit115, unit166, unit116] using c623
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit167, unit115] using c674
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit174 : (z 174 = true) := by
    simpa [unit225, unit278, unit224, unit277, unit288, unit282, unit289, unit239, unit240, neg3, neg4, unit300] using c3381
  have unit122 : (z 122 = true) := by
    simpa [unit172, unit173, unit174] using c978
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit122, unit117, unit114, unit172, unit116, unit115, unit119, unit168, unit112, unit110, unit109] using c3382
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit161, unit109, unit111] using c369
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  simpa [unit115, unit59, unit113, unit112, unit165] using c2640

theorem derive51_3384 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c3099 : ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ (z 162 = true) ∨ (z 212 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c3383 : ¬ (z 163 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 100 = true) ∨ (z 191 = true) ∨ ¬ (z 242 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c2658 : (z 109 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 212 = true) ∨ (z 162 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    : ¬ (z 100 = true) ∨ (z 191 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit256 : (z 256 = true) := by
    simpa [neg4] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg4] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg4, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg4] using c3370
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit157 : (z 157 = true) := by
    simpa [unit159, unit156] using c2896
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg4] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg3, neg4] using c3377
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
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit204, unit103] using c2523
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg3, neg4] using c3378
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, neg2] using c2268
  have unit99 : (z 99 = true) := by
    simpa [unit149, unit150, unit151] using c2370
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit242 : (z 242 = true) := by
    simpa [unit196, neg2, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit101 : (z 101 = true) := by
    simpa [neg0, unit151, unit99] using c2416
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit152, neg0] using c2466
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit153, unit101] using c2516
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit103, unit102] using c12
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit104, unit52] using c64
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit54, neg0, neg1, unit242, neg3, neg4] using c3383
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit105, unit53] using c116
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c425
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit106, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit109 : (z 109 = true) := by
    simpa [unit161, unit156, unit208, unit159, unit212, unit162] using c2658
  simpa [unit159, unit57, unit107, unit109] using c272

theorem derive51_3385 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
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
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c3384 : ¬ (z 100 = true) ∨ (z 191 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c3380 : (z 98 = true) ∨ (z 96 = true) ∨ ¬ (z 99 = true))
    (c2219 : (z 198 = true) ∨ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2170 : (z 95 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true))
    : (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg3] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg3] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg3, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg3, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg3] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg3] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg2, neg3] using c3377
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg2, neg3] using c3378
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit242 : (z 242 = true) := by
    simpa [unit196, neg1, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, neg1] using c2268
  have unit99 : (z 99 = true) := by
    simpa [unit149, unit150, unit151] using c2370
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, unit197, unit196] using c2129
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, neg0] using c2763
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit191, neg1, neg2, neg3] using c3384
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit96 : (z 96 = true) := by
    simpa [unit98, unit99] using c3380
  have unit146 : (z 146 = true) := by
    simpa [unit198, unit148, unit96] using c2219
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, neg1] using c2216
  simpa [unit95, neg0, unit146, neg1] using c2170

theorem derive51_3386 (z : ℕ → Bool)
    (c3321 : (z 307 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3352 : ¬ (z 308 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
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
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c3238 : (z 242 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c3385 : (z 145 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2761 : ¬ (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ ¬ (z 98 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c3379 : ¬ (z 145 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c3380 : (z 98 = true) ∨ (z 96 = true) ∨ ¬ (z 99 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true))
    (c2831 : (z 295 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ (z 293 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1472 : (z 183 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c3377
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg1, neg2] using c3378
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit196, unit295, unit245, unit246] using c3202
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, neg0] using c2268
  have unit242 : (z 242 = true) := by
    simpa [unit196, neg0, unit294, unit295, unit245, unit246, unit197] using c3238
  have unit99 : (z 99 = true) := by
    simpa [unit149, unit150, unit151] using c2370
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit145 : (z 145 = true) := by
    simpa [neg0, neg1, neg2] using c3385
  have unit195 : (z 195 = true) := by
    simpa [unit247, unit197, unit145] using c2127
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit145, unit197, neg0, unit148] using c2761
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit197, unit145, neg0] using c2172
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit145, neg0, neg1, neg2] using c3379
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit144 : (z 144 = true) := by
    simpa [unit194, unit195, unit196] using c2078
  have unit96 : (z 96 = true) := by
    simpa [unit98, unit99] using c3380
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit142 : (z 142 = true) := by
    simpa [unit92, unit143, unit144] using c2020
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit141 : (z 141 = true) := by
    simpa [unit91, unit142, unit143] using c1970
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit85, unit84, unit135] using c1616
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit295, unit236, unit187, unit293, unit240, unit241, unit242, unit300, unit301, unit309, unit308] using c2831
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit83, unit84] using c1560
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit81 : (z 81 = true) := by
    simpa [unit82, unit83] using c1509
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit183, unit81, unit133] using c1472
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit131, unit183, unit182] using c1429
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c1325
  simpa [unit181, unit180, unit182] using c1376

theorem derive51_3387 (z : ℕ → Bool)
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c3353 : ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2546 : (z 309 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c3377 : ¬ (z 214 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c3324 : (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 213 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c3099 : ¬ (z 158 = true) ∨ ¬ (z 156 = true) ∨ (z 162 = true) ∨ (z 212 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2423 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 152 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3378 : ¬ (z 198 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3386 : ¬ (z 147 = true) ∨ (z 215 = true) ∨ (z 259 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2935 : (z 147 = true) ∨ (z 148 = true) ∨ (z 145 = true) ∨ (z 197 = true) ∨ (z 201 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2842 : ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c2465 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 102 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1869 : (z 191 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 89 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2828 : ¬ (z 239 = true) ∨ (z 282 = true) ∨ ¬ (z 242 = true) ∨ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 309 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c3248 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 189 = true) ∨ (z 243 = true) ∨ (z 194 = true) ∨ (z 191 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2803 : ¬ (z 284 = true) ∨ ¬ (z 189 = true) ∨ (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c2988 : ¬ (z 140 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true) ∨ (z 141 = true) ∨ (z 190 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2657 : (z 161 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true))
    (c1398 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 282 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true))
    (c1572 : (z 185 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1510 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2919 : ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ ¬ (z 219 = true) ∨ (z 270 = true) ∨ (z 162 = true) ∨ (z 214 = true) ∨ (z 218 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c1459 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1416 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 79 = true))
    (c1419 : (z 182 = true) ∨ (z 130 = true) ∨ (z 132 = true) ∨ ¬ (z 80 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1370 : (z 79 = true) ∨ (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 131 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    : (z 215 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : (z 256 = true) := by
    simpa [neg1] using c2557
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit309, unit255, unit256] using c2546
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit307, unit257] using c43
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1] using c3368
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit260 : (z 260 = true) := by
    simpa [neg1, unit258] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg1, unit260] using c244
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1] using c3370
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
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit255, unit154] using c2531
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg1] using c3369
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg0, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg0, neg1] using c3377
  have unit216 : (z 216 = true) := by
    simpa [unit214, unit213] using c3324
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c435
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, neg0, unit268, unit264, unit212] using c2627
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit162, unit212, unit208, unit159] using c3099
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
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
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit202, unit152] using c2423
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit253, unit151, unit203] using c2430
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, unit202] using c2380
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, unit252, unit251] using c2337
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit308, unit248, unit300] using c2196
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit308, unit245, unit297] using c2046
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg0, neg1] using c3378
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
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
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg0, neg1] using c3386
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit147] using c2267
  have unit145 : (z 145 = true) := by
    simpa [unit147, unit148, unit197, unit201, unit150, unit151] using c2935
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit201, unit149, unit151] using c2372
  have unit98 : (z 98 = true) := by
    simpa [unit148, unit149, unit150] using c2320
  have unit195 : (z 195 = true) := by
    simpa [unit247, unit197, unit145] using c2127
  have unit95 : (z 95 = true) := by
    simpa [unit147, unit146, unit145] using c2171
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit99, unit98] using c2360
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit245, unit242, unit246, unit296, unit295] using c2842
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit99] using c2409
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit100, unit101, unit152] using c2465
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit194, unit92, unit144] using c2022
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, unit104] using c63
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, unit193, unit192] using c1929
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit139 : (z 139 = true) := by
    simpa [unit191, unit141, unit89] using c1869
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit158, unit56, unit106] using c222
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, unit107] using c268
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit308, unit239, unit291] using c1746
  have unit282 : (z 282 = true) := by
    simpa [unit239, unit242, unit301, unit302, unit251, unit252, unit309, unit308, unit307] using c2828
  have unit188 : (z 188 = true) := by
    simpa [unit240, unit190, unit138] using c1777
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit192, unit189, unit243, unit194, unit191] using c3248
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, unit159, unit160] using c328
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit189, unit289, unit190, unit240, unit288, unit239, unit308] using c2803
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, unit188] using c1735
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit188, unit138] using c1723
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit140, unit139, unit137, unit138, unit141, unit190] using c2988
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit161, unit271, unit270, unit218, unit159, unit214, unit162, neg0] using c2657
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit307, unit282] using c1398
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, unit188] using c1681
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit289, unit187, unit239] using c1688
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit187, unit137] using c1673
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit109, neg0, unit162] using c2637
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit293, unit237, unit240, unit294] using c3196
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit237, unit135, unit187] using c1630
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg0, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, neg0] using c2636
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit309, unit284, unit286] using c1493
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit84, unit83, unit134] using c1566
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit185, unit83, unit135] using c1572
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit82, unit83] using c1510
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit221, unit165, unit219, unit270, unit162, unit214, unit218] using c2919
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit133, unit134] using c1518
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit133] using c1467
  have unit80 : (z 80 = true) := by
    simpa [unit81, unit82] using c1459
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit132, unit184, unit183] using c1479
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit233, unit131, unit183] using c1430
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit81, unit80, unit131] using c1416
  have unit130 : (z 130 = true) := by
    simpa [unit182, unit132, unit80] using c1419
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit129 : (z 129 = true) := by
    simpa [unit79, unit130, unit131] using c1370
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit128 : (z 128 = true) := by
    simpa [unit129, unit180, unit130] using c1323
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit231] using c1283
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit230, unit128, unit180] using c1280
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  simpa [unit178, unit230, unit229, unit228] using c1237

theorem derive51_3388 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3368 : ¬ (z 208 = true) ∨ (z 259 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c3369 : ¬ (z 264 = true) ∨ (z 259 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c3370 : ¬ (z 211 = true) ∨ (z 259 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c3387 : (z 215 = true) ∨ (z 259 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : (z 259 = true) := by
  by_contra negated
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit256 : (z 256 = true) := by
    simpa [negated] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit308, unit206, unit256] using c94
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit260 : (z 260 = true) := by
    simpa [negated, unit258] using c191
  have unit208 : ¬ (z 208 = true) := by
    simpa [negated] using c3368
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, negated, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit264 : ¬ (z 264 = true) := by
    simpa [negated] using c3369
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c393
  have unit211 : ¬ (z 211 = true) := by
    simpa [negated] using c3370
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, unit211] using c285
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit215 : (z 215 = true) := by
    simpa [negated] using c3387
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit215] using c484
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit265, unit213, unit215] using c488
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit213, unit214] using c436
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit213] using c432
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c325
  simpa [unit161, unit160, unit162] using c376

theorem derive51_3389 (z : ℕ → Bool)
    (c3388 : (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 256 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  simpa [negated, unit259] using c2558

theorem derive51_3390 (z : ℕ → Bool)
    (c3388 : (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    : (z 258 = true) := by
  by_contra negated
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  simpa [unit259, negated] using c2744

theorem derive51_3391 (z : ℕ → Bool)
    (c3388 : (z 259 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    : (z 218 = true) := by
  by_contra negated
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  simpa [unit259, negated] using c2890

theorem derive51_3392 (z : ℕ → Bool)
    (c3388 : (z 259 = true))
    (c3366 : (z 206 = true))
    (c3059 : (z 209 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 259 = true))
    : (z 209 = true) := by
  by_contra negated
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  simpa [negated, unit206, unit259] using c3059

theorem derive51_3395 (z : ℕ → Bool)
    (c3392 : (z 209 = true))
    (c3388 : (z 259 = true))
    (c3352 : ¬ (z 308 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    : ¬ (z 261 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  simpa [unit308, unit209, unit259, negated] using c246

theorem derive51_3396 (z : ℕ → Bool)
    (c3395 : ¬ (z 261 = true))
    (c3347 : (z 261 = true) ∨ ¬ (z 262 = true))
    : ¬ (z 262 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit261 : ¬ (z 261 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3395
  simpa [unit261, negated] using c3347

theorem derive51_3397 (z : ℕ → Bool)
    (c3395 : ¬ (z 261 = true))
    (c3396 : ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    : (z 263 = true) := by
  by_contra negated
  have unit261 : ¬ (z 261 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3395
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  simpa [unit262, unit261, negated] using c341

theorem derive51_3398 (z : ℕ → Bool)
    (c3388 : (z 259 = true))
    (c3353 : ¬ (z 309 = true))
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    : ¬ (z 257 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit309, negated, unit259] using c146
  simpa [unit207, unit206, negated, unit205] using c88

theorem derive51_3399 (z : ℕ → Bool)
    (c3398 : ¬ (z 257 = true))
    (c3389 : ¬ (z 256 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    : (z 306 = true) := by
  by_contra negated
  have unit257 : ¬ (z 257 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3398
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  simpa [unit256, negated, unit257] using c37

theorem derive51_3400 (z : ℕ → Bool)
    (c3398 : ¬ (z 257 = true))
    (c3388 : (z 259 = true))
    (c3390 : (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    : (z 207 = true) := by
  by_contra negated
  have unit257 : ¬ (z 257 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3398
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  have unit258 : (z 258 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3390
  simpa [negated, unit257, unit258, unit259] using c144

theorem derive51_3401 (z : ℕ → Bool)
    (c3398 : ¬ (z 257 = true))
    (c3400 : (z 207 = true))
    (c3363 : (z 205 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    : ¬ (z 155 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit257 : ¬ (z 257 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3398
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  simpa [unit257, negated, unit205, unit207] using c86

theorem derive51_3402 (z : ℕ → Bool)
    (c3399 : (z 306 = true))
    (c3396 : ¬ (z 262 = true))
    (c3392 : (z 209 = true))
    (c3395 : ¬ (z 261 = true))
    (c3354 : (z 261 = true) ∨ (z 262 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 209 = true) ∨ (z 210 = true))
    : (z 210 = true) := by
  by_contra negated
  have unit306 : (z 306 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3399
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit261 : ¬ (z 261 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3395
  simpa [unit261, unit262, unit306, unit209, negated] using c3354

theorem derive51_3403 (z : ℕ → Bool)
    (c3400 : (z 207 = true))
    (c3390 : (z 258 = true))
    (c3366 : (z 206 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    : (z 208 = true) := by
  by_contra negated
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  have unit258 : (z 258 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3390
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  simpa [negated, unit207, unit258, unit206] using c140

theorem derive51_3410 (z : ℕ → Bool)
    (c3400 : (z 207 = true))
    (c3389 : ¬ (z 256 = true))
    (c3363 : (z 205 = true))
    (c3399 : (z 306 = true))
    (c3353 : ¬ (z 309 = true))
    (c3352 : ¬ (z 308 = true))
    (c3321 : (z 307 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c3313 : ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 309 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c3285 : ¬ (z 249 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 300 = true) ∨ (z 250 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c1986 : (z 193 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 252 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 201 = true) ∨ (z 200 = true) ∨ (z 196 = true) ∨ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit306 : (z 306 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3399
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg3, neg2, neg0] using c2381
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, neg2] using c2426
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c2475
  have unit255 : (z 255 = true) := by
    simpa [unit207, unit205, unit204, unit309] using c3313
  have unit305 : (z 305 = true) := by
    simpa [unit309, unit256, unit255] using c2543
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit306, unit205] using c2539
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit305, unit255] using c2489
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit308, unit254, unit306] using c2496
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, neg0] using c2393
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c2442
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit303, neg2, unit253] using c2388
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, neg0] using c2334
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit303, unit302] using c2345
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit249, neg1, unit250] using c3285
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit248 : (z 248 = true) := by
    simpa [neg1, unit249] using c2184
  have unit298 : (z 298 = true) := by
    simpa [unit308, unit300, unit248] using c2193
  have unit246 : (z 246 = true) := by
    simpa [neg4, neg1, unit248] using c2136
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit307, unit299] using c2147
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, neg1] using c2089
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg5, neg7, unit245] using c1986
  simpa [neg6, unit244, unit245, unit246] using c2036

theorem derive51_3416 (z : ℕ → Bool)
    (c3352 : ¬ (z 308 = true))
    (c3399 : (z 306 = true))
    (c3389 : ¬ (z 256 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2496 : (z 308 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 304 = true) ∨ ¬ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit306 : (z 306 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3399
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  have unit305 : (z 305 = true) := by
    simpa [neg0, unit306] using c2492
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit308, neg0, unit306] using c2496
  have unit255 : (z 255 = true) := by
    simpa [unit256, unit306, unit305] using c2545
  simpa [unit254, neg1, unit255] using c2484

theorem derive51_3424 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c3389 : ¬ (z 256 = true))
    (c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 255 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, neg0, neg2] using c2489
  simpa [unit309, unit305, unit256, neg2] using c2543

theorem derive51_3425 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c3424 : ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 255 = true))
    : (z 253 = true) ∨ (z 252 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit254 : (z 254 = true) := by
    simpa [neg0, neg1] using c2433
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit205] using c2534
  simpa [unit254, neg0, unit255] using c3424

theorem derive51_3428 (z : ℕ → Bool)
    (c3366 : (z 206 = true))
    (c3389 : ¬ (z 256 = true))
    (c3363 : (z 205 = true))
    (c3399 : (z 306 = true))
    (c3401 : ¬ (z 155 = true))
    (c3425 : (z 253 = true) ∨ (z 252 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2436 : (z 202 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    : ¬ (z 255 = true) ∨ (z 252 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit306 : (z 306 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3399
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  have unit253 : (z 253 = true) := by
    simpa [neg1] using c3425
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit256, neg0, unit206] using c34
  have unit254 : (z 254 = true) := by
    simpa [neg0, unit306, unit205] using c2539
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit202 : (z 202 = true) := by
    simpa [neg1, unit253, unit254] using c2436
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit204] using c2476
  simpa [unit154, unit204, neg0, unit203] using c2532

theorem derive51_3429 (z : ℕ → Bool)
    (c3353 : ¬ (z 309 = true))
    (c3400 : (z 207 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c3425 : (z 253 = true) ∨ (z 252 = true))
    (c3416 : ¬ (z 304 = true) ∨ ¬ (z 253 = true))
    (c3428 : ¬ (z 255 = true) ∨ (z 252 = true))
    (c3313 : ¬ (z 207 = true) ∨ ¬ (z 205 = true) ∨ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 309 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    : (z 252 = true) := by
  by_contra negated
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit253 : (z 253 = true) := by
    simpa [negated] using c3425
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit253] using c3416
  have unit255 : ¬ (z 255 = true) := by
    simpa [negated] using c3428
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit207, unit205, unit255, unit309] using c3313
  have unit154 : (z 154 = true) := by
    simpa [unit255, unit205, unit206] using c32
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit205] using c2534
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit304, negated, unit254] using c2435
  simpa [unit203, unit202, unit204] using c2475

theorem derive51_3430 (z : ℕ → Bool)
    (c3363 : (z 205 = true))
    (c3366 : (z 206 = true))
    (c3398 : ¬ (z 257 = true))
    (c3353 : ¬ (z 309 = true))
    (c3429 : (z 252 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c3416 : ¬ (z 304 = true) ∨ ¬ (z 253 = true))
    (c2386 : (z 201 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c3410 : ¬ (z 252 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 201 = true) ∨ (z 200 = true) ∨ (z 196 = true) ∨ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true))
    : ¬ (z 253 = true) ∨ (z 251 = true) ∨ (z 197 = true) ∨ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit257 : ¬ (z 257 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3398
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit252 : (z 252 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3429
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg1, unit252] using c2334
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit205, unit206, unit257, unit250, unit309] using c3173
  have unit249 : (z 249 = true) := by
    simpa [unit250, neg1] using c2283
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg0] using c3416
  have unit201 : (z 201 = true) := by
    simpa [neg1, unit252, neg0] using c2386
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg1, unit252, neg0] using c2389
  have unit302 : (z 302 = true) := by
    simpa [unit309, unit304, unit252] using c2393
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit202, unit201, unit252] using c2382
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg1, unit303, unit302] using c2345
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit248 : (z 248 = true) := by
    simpa [unit300, unit250, unit198] using c2235
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg2, unit198] using c2176
  have unit247 : (z 247 = true) := by
    simpa [neg2, unit248, unit249] using c2186
  simpa [unit252, unit247, unit201, unit200, unit196, neg3, neg4, neg5] using c3410

theorem derive51_3431 (z : ℕ → Bool)
    (c3399 : (z 306 = true))
    (c3363 : (z 205 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    : (z 254 = true) ∨ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit306 : (z 306 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3399
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  have unit255 : (z 255 = true) := by
    simpa [neg0, neg1] using c2483
  simpa [neg0, unit255, unit306, unit205] using c2539

theorem derive51_3432 (z : ℕ → Bool)
    (c3429 : (z 252 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c3431 : (z 254 = true) ∨ (z 253 = true))
    : (z 253 = true) := by
  by_contra negated
  have unit252 : (z 252 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3429
  have unit254 : ¬ (z 254 = true) := by
    simpa [negated, unit252] using c2434
  simpa [unit254, negated] using c3431

theorem derive51_3433 (z : ℕ → Bool)
    (c3432 : (z 253 = true))
    (c3416 : ¬ (z 304 = true) ∨ ¬ (z 253 = true))
    : ¬ (z 304 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit253 : (z 253 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3432
  simpa [negated, unit253] using c3416

theorem derive51_3434 (z : ℕ → Bool)
    (c3433 : ¬ (z 304 = true))
    (c3353 : ¬ (z 309 = true))
    (c3429 : (z 252 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    : (z 302 = true) := by
  by_contra negated
  have unit304 : ¬ (z 304 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3433
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit252 : (z 252 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3429
  simpa [unit309, negated, unit304, unit252] using c2393

theorem derive51_3436 (z : ℕ → Bool)
    (c3403 : (z 208 = true))
    (c3401 : ¬ (z 155 = true))
    (c3392 : (z 209 = true))
    (c3402 : (z 210 = true))
    (c3396 : ¬ (z 262 = true))
    (c3397 : (z 263 = true))
    (c3353 : ¬ (z 309 = true))
    (c3391 : (z 218 = true))
    (c3167 : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    : (z 156 = true) ∨ ¬ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit208 : (z 208 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3403
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit210 : (z 210 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3402
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  have unit263 : (z 263 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3397
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit218 : (z 218 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3391
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg0, unit155, unit208] using c3167
  have unit157 : (z 157 = true) := by
    simpa [neg0, unit155] using c125
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c226
  have unit211 : (z 211 = true) := by
    simpa [unit159, unit210, unit209] using c287
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit262, unit160, unit210] using c338
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit211] using c3093
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit216 : (z 216 = true) := by
    simpa [unit164, neg1, unit214] using c537
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit309, unit216, unit266] using c596
  simpa [unit268, unit166, unit216, unit218] using c638

theorem derive51_3438 (z : ℕ → Bool)
    (c3400 : (z 207 = true))
    (c3401 : ¬ (z 155 = true))
    (c3395 : ¬ (z 261 = true))
    (c3392 : (z 209 = true))
    (c3402 : (z 210 = true))
    (c3396 : ¬ (z 262 = true))
    (c3397 : (z 263 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    : ¬ (z 156 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  have unit261 : ¬ (z 261 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3395
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit210 : (z 210 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3402
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  have unit263 : (z 263 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3397
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, neg0, unit207] using c131
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, neg0] using c176
  have unit159 : (z 159 = true) := by
    simpa [unit157, neg0] using c2896
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit214 : (z 214 = true) := by
    simpa [unit264, unit212, unit162] using c435
  simpa [unit163, neg1, unit214, unit213] using c487

theorem derive51_3439 (z : ℕ → Bool)
    (c3401 : ¬ (z 155 = true))
    (c3392 : (z 209 = true))
    (c3402 : (z 210 = true))
    (c3397 : (z 263 = true))
    (c3388 : (z 259 = true))
    (c3396 : ¬ (z 262 = true))
    (c3403 : (z 208 = true))
    (c3438 : ¬ (z 156 = true) ∨ (z 215 = true))
    (c3167 : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true))
    (c2754 : (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 160 = true) ∨ (z 213 = true) ∨ ¬ (z 211 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    : (z 215 = true) := by
  by_contra negated
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit210 : (z 210 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3402
  have unit263 : (z 263 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3397
  have unit259 : (z 259 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3388
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  have unit208 : (z 208 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3403
  have unit156 : ¬ (z 156 = true) := by
    simpa [negated] using c3438
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit155, unit208] using c3167
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c125
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c226
  have unit211 : (z 211 = true) := by
    simpa [unit159, unit210, unit209] using c287
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit262, unit160, unit210] using c338
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c384
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264] using c3350
  simpa [unit265, unit262, unit160, unit213, unit211, negated, unit208, unit259] using c2754

theorem derive51_3440 (z : ℕ → Bool)
    (c3439 : (z 215 = true))
    (c3436 : (z 156 = true) ∨ ¬ (z 215 = true))
    : (z 156 = true) := by
  by_contra negated
  have unit215 : (z 215 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3439
  simpa [negated, unit215] using c3436

theorem derive51_3442 (z : ℕ → Bool)
    (c3440 : (z 156 = true))
    (c3401 : ¬ (z 155 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    : ¬ (z 154 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit156 : (z 156 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3440
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  simpa [unit155, negated, unit156] using c74

theorem derive51_3443 (z : ℕ → Bool)
    (c3440 : (z 156 = true))
    (c3401 : ¬ (z 155 = true))
    (c3400 : (z 207 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    : ¬ (z 157 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit156 : (z 156 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3440
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  have unit207 : (z 207 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3400
  simpa [unit155, unit156, unit207, negated] using c131

theorem derive51_3444 (z : ℕ → Bool)
    (c3442 : ¬ (z 154 = true))
    (c3401 : ¬ (z 155 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    : (z 204 = true) := by
  by_contra negated
  have unit154 : ¬ (z 154 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3442
  have unit155 : ¬ (z 155 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3401
  simpa [unit154, negated, unit155] using c21

theorem derive51_3445 (z : ℕ → Bool)
    (c3442 : ¬ (z 154 = true))
    (c3366 : (z 206 = true))
    (c3363 : (z 205 = true))
    (c32 : (z 154 = true) ∨ (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 206 = true))
    : (z 255 = true) := by
  by_contra negated
  have unit154 : ¬ (z 154 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3442
  have unit206 : (z 206 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3366
  have unit205 : (z 205 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3363
  simpa [unit154, negated, unit205, unit206] using c32

theorem derive51_3446 (z : ℕ → Bool)
    (c3443 : ¬ (z 157 = true))
    (c3440 : (z 156 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    : ¬ (z 158 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit157 : ¬ (z 157 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3443
  have unit156 : (z 156 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3440
  simpa [unit157, unit156, negated] using c176

theorem derive51_3447 (z : ℕ → Bool)
    (c3443 : ¬ (z 157 = true))
    (c3440 : (z 156 = true))
    (c2896 : (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 156 = true))
    : (z 159 = true) := by
  by_contra negated
  have unit157 : ¬ (z 157 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3443
  have unit156 : (z 156 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3440
  simpa [unit157, negated, unit156] using c2896

theorem derive51_3448 (z : ℕ → Bool)
    (c3444 : (z 204 = true))
    (c3445 : (z 255 = true))
    (c3442 : ¬ (z 154 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    : ¬ (z 203 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit204 : (z 204 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3444
  have unit255 : (z 255 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3445
  have unit154 : ¬ (z 154 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3442
  simpa [unit154, unit204, unit255, negated] using c2532

theorem derive51_3449 (z : ℕ → Bool)
    (c3445 : (z 255 = true))
    (c3353 : ¬ (z 309 = true))
    (c3389 : ¬ (z 256 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    : (z 305 = true) := by
  by_contra negated
  have unit255 : (z 255 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3445
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit256 : ¬ (z 256 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3389
  simpa [unit309, negated, unit256, unit255] using c2543

theorem derive51_3451 (z : ℕ → Bool)
    (c3447 : (z 159 = true))
    (c3392 : (z 209 = true))
    (c3395 : ¬ (z 261 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    : ¬ (z 211 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit159 : (z 159 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3447
  have unit209 : (z 209 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3392
  have unit261 : ¬ (z 261 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3395
  simpa [unit261, unit159, unit209, negated] using c288

theorem derive51_3452 (z : ℕ → Bool)
    (c3447 : (z 159 = true))
    (c3446 : ¬ (z 158 = true))
    (c3402 : (z 210 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    : ¬ (z 160 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit159 : (z 159 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3447
  have unit158 : ¬ (z 158 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3446
  have unit210 : (z 210 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3402
  simpa [unit158, unit159, unit210, negated] using c281

theorem derive51_3453 (z : ℕ → Bool)
    (c3447 : (z 159 = true))
    (c3452 : ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    : (z 162 = true) := by
  by_contra negated
  have unit159 : (z 159 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3447
  have unit160 : ¬ (z 160 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3452
  simpa [unit160, negated, unit159] using c2859

theorem derive51_3454 (z : ℕ → Bool)
    (c3448 : ¬ (z 203 = true))
    (c3444 : (z 204 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    : ¬ (z 202 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit203 : ¬ (z 203 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3448
  have unit204 : (z 204 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3444
  simpa [unit203, negated, unit204] using c2476

theorem derive51_3455 (z : ℕ → Bool)
    (c3448 : ¬ (z 203 = true))
    (c3454 : ¬ (z 202 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : (z 201 = true) := by
  by_contra negated
  have unit203 : ¬ (z 203 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3448
  have unit202 : ¬ (z 202 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3454
  simpa [unit202, negated, unit203] using c2425

theorem derive51_3456 (z : ℕ → Bool)
    (c3449 : (z 305 = true))
    (c3433 : ¬ (z 304 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    : ¬ (z 303 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit305 : (z 305 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3449
  have unit304 : ¬ (z 304 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3433
  simpa [unit304, negated, unit305] using c2442

theorem derive51_3457 (z : ℕ → Bool)
    (c3451 : ¬ (z 211 = true))
    (c3402 : (z 210 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    : ¬ (z 212 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit211 : ¬ (z 211 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3451
  have unit210 : (z 210 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3402
  simpa [unit211, unit210, negated] using c334

theorem derive51_3458 (z : ℕ → Bool)
    (c3451 : ¬ (z 211 = true))
    (c3457 : ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    : (z 213 = true) := by
  by_contra negated
  have unit211 : ¬ (z 211 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3451
  have unit212 : ¬ (z 212 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3457
  simpa [unit212, unit211, negated] using c383

theorem derive51_3459 (z : ℕ → Bool)
    (c3452 : ¬ (z 160 = true))
    (c3447 : (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    : ¬ (z 161 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit160 : ¬ (z 160 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3452
  have unit159 : (z 159 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3447
  simpa [unit160, unit159, negated] using c326

theorem derive51_3460 (z : ℕ → Bool)
    (c3455 : (z 201 = true))
    (c3454 : ¬ (z 202 = true))
    (c3429 : (z 252 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    : ¬ (z 200 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit201 : (z 201 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3455
  have unit202 : ¬ (z 202 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3454
  have unit252 : (z 252 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3429
  simpa [unit202, unit201, unit252, negated] using c2382

theorem derive51_3461 (z : ℕ → Bool)
    (c3455 : (z 201 = true))
    (c3432 : (z 253 = true))
    (c3456 : ¬ (z 303 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    : ¬ (z 251 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit201 : (z 201 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3455
  have unit253 : (z 253 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3432
  have unit303 : ¬ (z 303 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3456
  simpa [unit303, unit201, negated, unit253] using c2388

theorem derive51_3462 (z : ℕ → Bool)
    (c3457 : ¬ (z 212 = true))
    (c3397 : (z 263 = true))
    (c3396 : ¬ (z 262 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    : ¬ (z 264 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit212 : ¬ (z 212 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3457
  have unit263 : (z 263 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3397
  have unit262 : ¬ (z 262 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3396
  simpa [unit212, unit262, unit263, negated] using c394

theorem derive51_3463 (z : ℕ → Bool)
    (c3458 : (z 213 = true))
    (c3353 : ¬ (z 309 = true))
    (c3397 : (z 263 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    : ¬ (z 265 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit213 : (z 213 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3458
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit263 : (z 263 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3397
  simpa [unit309, unit213, unit263, negated] using c446

theorem derive51_3464 (z : ℕ → Bool)
    (c3458 : (z 213 = true))
    (c3439 : (z 215 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    : (z 214 = true) := by
  by_contra negated
  have unit213 : (z 213 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3458
  have unit215 : (z 215 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3439
  simpa [negated, unit213, unit215] using c484

theorem derive51_3465 (z : ℕ → Bool)
    (c3459 : ¬ (z 161 = true))
    (c3453 : (z 162 = true))
    (c3458 : (z 213 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 163 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit161 : ¬ (z 161 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3459
  have unit162 : (z 162 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3453
  have unit213 : (z 213 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3458
  simpa [unit161, unit162, unit213, negated] using c431

theorem derive51_3466 (z : ℕ → Bool)
    (c3460 : ¬ (z 200 = true))
    (c3455 : (z 201 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    : ¬ (z 199 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit200 : ¬ (z 200 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3460
  have unit201 : (z 201 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3455
  simpa [unit200, negated, unit201] using c2326

theorem derive51_3467 (z : ℕ → Bool)
    (c3461 : ¬ (z 251 = true))
    (c3429 : (z 252 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    : ¬ (z 250 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit251 : ¬ (z 251 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3461
  have unit252 : (z 252 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3429
  simpa [unit251, negated, unit252] using c2334

theorem derive51_3468 (z : ℕ → Bool)
    (c3461 : ¬ (z 251 = true))
    (c3456 : ¬ (z 303 = true))
    (c3434 : (z 302 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    : ¬ (z 301 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit251 : ¬ (z 251 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3461
  have unit303 : ¬ (z 303 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3456
  have unit302 : (z 302 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3434
  simpa [unit251, unit303, unit302, negated] using c2345

theorem derive51_3469 (z : ℕ → Bool)
    (c3463 : ¬ (z 265 = true))
    (c3462 : ¬ (z 264 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    : (z 266 = true) := by
  by_contra negated
  have unit265 : ¬ (z 265 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3463
  have unit264 : ¬ (z 264 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3462
  simpa [unit265, unit264, negated] using c491

theorem derive51_3470 (z : ℕ → Bool)
    (c3463 : ¬ (z 265 = true))
    (c3352 : ¬ (z 308 = true))
    (c3439 : (z 215 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    : (z 267 = true) := by
  by_contra negated
  have unit265 : ¬ (z 265 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3463
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit215 : (z 215 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3439
  simpa [unit308, unit265, negated, unit215] using c543

theorem derive51_3471 (z : ℕ → Bool)
    (c3465 : ¬ (z 163 = true))
    (c3453 : (z 162 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    : ¬ (z 164 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit163 : ¬ (z 163 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3465
  have unit162 : (z 162 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3453
  simpa [unit163, unit162, negated] using c476

theorem derive51_3472 (z : ℕ → Bool)
    (c3465 : ¬ (z 163 = true))
    (c3471 : ¬ (z 164 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    : (z 165 = true) := by
  by_contra negated
  have unit163 : ¬ (z 163 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3465
  have unit164 : ¬ (z 164 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3471
  simpa [unit164, unit163, negated] using c525

theorem derive51_3473 (z : ℕ → Bool)
    (c3466 : ¬ (z 199 = true))
    (c3460 : ¬ (z 200 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    : (z 198 = true) := by
  by_contra negated
  have unit199 : ¬ (z 199 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3466
  have unit200 : ¬ (z 200 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3460
  simpa [unit199, negated, unit200] using c2275

theorem derive51_3474 (z : ℕ → Bool)
    (c3467 : ¬ (z 250 = true))
    (c3461 : ¬ (z 251 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    : (z 249 = true) := by
  by_contra negated
  have unit250 : ¬ (z 250 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3467
  have unit251 : ¬ (z 251 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3461
  simpa [unit250, negated, unit251] using c2283

theorem derive51_3475 (z : ℕ → Bool)
    (c3468 : ¬ (z 301 = true))
    (c3434 : (z 302 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    : ¬ (z 300 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit301 : ¬ (z 301 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3468
  have unit302 : (z 302 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3434
  simpa [unit301, negated, unit302] using c2292

theorem derive51_3476 (z : ℕ → Bool)
    (c3468 : ¬ (z 301 = true))
    (c3475 : ¬ (z 300 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    : (z 299 = true) := by
  by_contra negated
  have unit301 : ¬ (z 301 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3468
  have unit300 : ¬ (z 300 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3475
  simpa [unit300, negated, unit301] using c2241

theorem derive51_3477 (z : ℕ → Bool)
    (c3469 : (z 266 = true))
    (c3464 : (z 214 = true))
    (c3439 : (z 215 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    : (z 216 = true) := by
  by_contra negated
  have unit266 : (z 266 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3469
  have unit214 : (z 214 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3464
  have unit215 : (z 215 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3439
  simpa [negated, unit215, unit266, unit214] using c540

theorem derive51_3478 (z : ℕ → Bool)
    (c3472 : (z 165 = true))
    (c3471 : ¬ (z 164 = true))
    (c3477 : (z 216 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    : ¬ (z 166 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit165 : (z 165 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3472
  have unit164 : ¬ (z 164 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3471
  have unit216 : (z 216 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3477
  simpa [unit164, unit165, unit216, negated] using c581

theorem derive51_3479 (z : ℕ → Bool)
    (c3472 : (z 165 = true))
    (c3478 : ¬ (z 166 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    : ¬ (z 167 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit165 : (z 165 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3472
  have unit166 : ¬ (z 166 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3478
  simpa [unit166, unit165, negated] using c626

theorem derive51_3480 (z : ℕ → Bool)
    (c3474 : (z 249 = true))
    (c3454 : ¬ (z 202 = true))
    (c3460 : ¬ (z 200 = true))
    (c3291 : (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 249 = true))
    : ¬ (z 197 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit249 : (z 249 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3474
  have unit202 : ¬ (z 202 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3454
  have unit200 : ¬ (z 200 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3460
  simpa [unit200, unit202, negated, unit249] using c3291

theorem derive51_3481 (z : ℕ → Bool)
    (c3475 : ¬ (z 300 = true))
    (c3467 : ¬ (z 250 = true))
    (c3473 : (z 198 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    : (z 248 = true) := by
  by_contra negated
  have unit300 : ¬ (z 300 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3475
  have unit250 : ¬ (z 250 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3467
  have unit198 : (z 198 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3473
  simpa [unit300, negated, unit250, unit198] using c2235

theorem derive51_3482 (z : ℕ → Bool)
    (c3477 : (z 216 = true))
    (c3469 : (z 266 = true))
    (c3353 : ¬ (z 309 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    : ¬ (z 268 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit216 : (z 216 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3477
  have unit266 : (z 266 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3469
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  simpa [unit309, unit216, unit266, negated] using c596

theorem derive51_3483 (z : ℕ → Bool)
    (c3477 : (z 216 = true))
    (c3439 : (z 215 = true))
    (c3470 : (z 267 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    : (z 217 = true) := by
  by_contra negated
  have unit216 : (z 216 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3477
  have unit215 : (z 215 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3439
  have unit267 : (z 267 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3470
  simpa [negated, unit216, unit267, unit215] using c590

theorem derive51_3484 (z : ℕ → Bool)
    (c3479 : ¬ (z 167 = true))
    (c3478 : ¬ (z 166 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    : (z 168 = true) := by
  by_contra negated
  have unit167 : ¬ (z 167 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3479
  have unit166 : ¬ (z 166 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3478
  simpa [unit167, unit166, negated] using c675

theorem derive51_3485 (z : ℕ → Bool)
    (c3479 : ¬ (z 167 = true))
    (c3391 : (z 218 = true))
    (c3483 : (z 217 = true))
    (c687 : (z 167 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    : (z 219 = true) := by
  by_contra negated
  have unit167 : ¬ (z 167 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3479
  have unit218 : (z 218 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3391
  have unit217 : (z 217 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3483
  simpa [unit167, negated, unit218, unit217] using c687

theorem derive51_3486 (z : ℕ → Bool)
    (c3480 : ¬ (z 197 = true))
    (c3473 : (z 198 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : ¬ (z 196 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit197 : ¬ (z 197 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3480
  have unit198 : (z 198 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3473
  simpa [unit197, negated, unit198] using c2176

theorem derive51_3487 (z : ℕ → Bool)
    (c3481 : (z 248 = true))
    (c3474 : (z 249 = true))
    (c3480 : ¬ (z 197 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    : (z 247 = true) := by
  by_contra negated
  have unit248 : (z 248 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3481
  have unit249 : (z 249 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3474
  have unit197 : ¬ (z 197 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3480
  simpa [unit197, negated, unit248, unit249] using c2186

theorem derive51_3488 (z : ℕ → Bool)
    (c3481 : (z 248 = true))
    (c3487 : (z 247 = true))
    (c3486 : ¬ (z 196 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    : (z 246 = true) := by
  by_contra negated
  have unit248 : (z 248 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3481
  have unit247 : (z 247 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3487
  have unit196 : ¬ (z 196 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3486
  simpa [unit196, negated, unit247, unit248] using c2136

theorem derive51_3489 (z : ℕ → Bool)
    (c3481 : (z 248 = true))
    (c3352 : ¬ (z 308 = true))
    (c3475 : ¬ (z 300 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    : (z 298 = true) := by
  by_contra negated
  have unit248 : (z 248 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3481
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit300 : ¬ (z 300 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3475
  simpa [unit308, negated, unit300, unit248] using c2193

theorem derive51_3490 (z : ℕ → Bool)
    (c3482 : ¬ (z 268 = true))
    (c3470 : (z 267 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    : ¬ (z 269 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit268 : ¬ (z 268 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3482
  have unit267 : (z 267 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3470
  simpa [unit268, unit267, negated] using c642

theorem derive51_3491 (z : ℕ → Bool)
    (c3482 : ¬ (z 268 = true))
    (c3352 : ¬ (z 308 = true))
    (c3391 : (z 218 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    : (z 270 = true) := by
  by_contra negated
  have unit268 : ¬ (z 268 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3482
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit218 : (z 218 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3391
  simpa [unit308, unit268, negated, unit218] using c693

theorem derive51_3492 (z : ℕ → Bool)
    (c3484 : (z 168 = true))
    (c3485 : (z 219 = true))
    (c3479 : ¬ (z 167 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    : ¬ (z 169 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit168 : (z 168 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3484
  have unit219 : (z 219 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3485
  have unit167 : ¬ (z 167 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3479
  simpa [unit167, unit168, unit219, negated] using c731

theorem derive51_3493 (z : ℕ → Bool)
    (c3485 : (z 219 = true))
    (c3391 : (z 218 = true))
    (c3491 : (z 270 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    : (z 220 = true) := by
  by_contra negated
  have unit219 : (z 219 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3485
  have unit218 : (z 218 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3391
  have unit270 : (z 270 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3491
  simpa [negated, unit219, unit270, unit218] using c740

theorem derive51_3494 (z : ℕ → Bool)
    (c3485 : (z 219 = true))
    (c3490 : ¬ (z 269 = true))
    (c3353 : ¬ (z 309 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    : (z 271 = true) := by
  by_contra negated
  have unit219 : (z 219 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3485
  have unit269 : ¬ (z 269 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3490
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  simpa [unit309, unit269, negated, unit219] using c743

theorem derive51_3495 (z : ℕ → Bool)
    (c3486 : ¬ (z 196 = true))
    (c3480 : ¬ (z 197 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    : (z 195 = true) := by
  by_contra negated
  have unit196 : ¬ (z 196 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3486
  have unit197 : ¬ (z 197 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3480
  simpa [unit196, negated, unit197] using c2125

theorem derive51_3496 (z : ℕ → Bool)
    (c3488 : (z 246 = true))
    (c3486 : ¬ (z 196 = true))
    (c3495 : (z 195 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    : ¬ (z 194 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit246 : (z 246 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3488
  have unit196 : ¬ (z 196 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3486
  have unit195 : (z 195 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3495
  simpa [unit196, unit195, unit246, negated] using c2082

theorem derive51_3497 (z : ℕ → Bool)
    (c3489 : (z 298 = true))
    (c3321 : (z 307 = true))
    (c3476 : (z 299 = true))
    (c2147 : (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 299 = true))
    : (z 297 = true) := by
  by_contra negated
  have unit298 : (z 298 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3489
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit299 : (z 299 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3476
  simpa [negated, unit298, unit307, unit299] using c2147

theorem derive51_3498 (z : ℕ → Bool)
    (c3489 : (z 298 = true))
    (c3353 : ¬ (z 309 = true))
    (c3488 : (z 246 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    : ¬ (z 296 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit298 : (z 298 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3489
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit246 : (z 246 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3488
  simpa [unit309, unit246, negated, unit298] using c2096

theorem derive51_3499 (z : ℕ → Bool)
    (c3492 : ¬ (z 169 = true))
    (c3484 : (z 168 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    : ¬ (z 170 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit169 : ¬ (z 169 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3492
  have unit168 : (z 168 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3484
  simpa [unit169, unit168, negated] using c776

theorem derive51_3500 (z : ℕ → Bool)
    (c3493 : (z 220 = true))
    (c3494 : (z 271 = true))
    (c3485 : (z 219 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    : (z 221 = true) := by
  by_contra negated
  have unit220 : (z 220 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3493
  have unit271 : (z 271 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3494
  have unit219 : (z 219 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3485
  simpa [negated, unit220, unit271, unit219] using c790

theorem derive51_3501 (z : ℕ → Bool)
    (c3494 : (z 271 = true))
    (c3321 : (z 307 = true))
    (c3491 : (z 270 = true))
    (c798 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 270 = true))
    : (z 272 = true) := by
  by_contra negated
  have unit271 : (z 271 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3494
  have unit307 : (z 307 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3321
  have unit270 : (z 270 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3491
  simpa [negated, unit271, unit307, unit270] using c798

theorem derive51_3502 (z : ℕ → Bool)
    (c3495 : (z 195 = true))
    (c3496 : ¬ (z 194 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    : ¬ (z 193 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit195 : (z 195 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3495
  have unit194 : ¬ (z 194 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3496
  simpa [unit194, negated, unit195] using c2026

theorem derive51_3503 (z : ℕ → Bool)
    (c3497 : (z 297 = true))
    (c3487 : (z 247 = true))
    (c3488 : (z 246 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    : (z 245 = true) := by
  by_contra negated
  have unit297 : (z 297 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3497
  have unit247 : (z 247 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3487
  have unit246 : (z 246 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3488
  simpa [negated, unit246, unit297, unit247] using c2089

theorem derive51_3504 (z : ℕ → Bool)
    (c3497 : (z 297 = true))
    (c3352 : ¬ (z 308 = true))
    (c3503 : (z 245 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    : ¬ (z 295 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit297 : (z 297 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3497
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit245 : (z 245 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3503
  simpa [unit308, unit245, negated, unit297] using c2046

theorem derive51_3505 (z : ℕ → Bool)
    (c3498 : ¬ (z 296 = true))
    (c3504 : ¬ (z 295 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    : (z 294 = true) := by
  by_contra negated
  have unit296 : ¬ (z 296 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3498
  have unit295 : ¬ (z 295 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3504
  simpa [unit295, negated, unit296] using c1991

theorem derive51_3506 (z : ℕ → Bool)
    (c3499 : ¬ (z 170 = true))
    (c3500 : (z 221 = true))
    (c3493 : (z 220 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    : (z 222 = true) := by
  by_contra negated
  have unit170 : ¬ (z 170 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3499
  have unit221 : (z 221 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3500
  have unit220 : (z 220 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3493
  simpa [unit170, negated, unit221, unit220] using c837

theorem derive51_3507 (z : ℕ → Bool)
    (c3499 : ¬ (z 170 = true))
    (c3492 : ¬ (z 169 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    : (z 171 = true) := by
  by_contra negated
  have unit170 : ¬ (z 170 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3499
  have unit169 : ¬ (z 169 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3492
  simpa [unit170, unit169, negated] using c825

theorem derive51_3508 (z : ℕ → Bool)
    (c3500 : (z 221 = true))
    (c3352 : ¬ (z 308 = true))
    (c3494 : (z 271 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    : ¬ (z 273 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit221 : (z 221 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3500
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit271 : (z 271 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3494
  simpa [unit308, unit221, unit271, negated] using c846

theorem derive51_3509 (z : ℕ → Bool)
    (c3502 : ¬ (z 193 = true))
    (c3496 : ¬ (z 194 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    : (z 192 = true) := by
  by_contra negated
  have unit193 : ¬ (z 193 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3502
  have unit194 : ¬ (z 194 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3496
  simpa [unit193, negated, unit194] using c1975

theorem derive51_3510 (z : ℕ → Bool)
    (c3502 : ¬ (z 193 = true))
    (c3432 : (z 253 = true))
    (c3461 : ¬ (z 251 = true))
    (c3496 : ¬ (z 194 = true))
    (c3480 : ¬ (z 197 = true))
    (c3430 : ¬ (z 253 = true) ∨ (z 251 = true) ∨ (z 197 = true) ∨ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true))
    : (z 243 = true) := by
  by_contra negated
  have unit193 : ¬ (z 193 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3502
  have unit253 : (z 253 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3432
  have unit251 : ¬ (z 251 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3461
  have unit194 : ¬ (z 194 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3496
  have unit197 : ¬ (z 197 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3480
  simpa [unit253, unit251, unit197, unit193, unit194, negated] using c3430

theorem derive51_3511 (z : ℕ → Bool)
    (c3503 : (z 245 = true))
    (c3496 : ¬ (z 194 = true))
    (c3488 : (z 246 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    : (z 244 = true) := by
  by_contra negated
  have unit245 : (z 245 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3503
  have unit194 : ¬ (z 194 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3496
  have unit246 : (z 246 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3488
  simpa [unit194, negated, unit245, unit246] using c2036

theorem derive51_3512 (z : ℕ → Bool)
    (c3506 : (z 222 = true))
    (c3353 : ¬ (z 309 = true))
    (c3501 : (z 272 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    : ¬ (z 274 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit222 : (z 222 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3506
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit272 : (z 272 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3501
  simpa [unit309, unit222, unit272, negated] using c896

theorem derive51_3513 (z : ℕ → Bool)
    (c3507 : (z 171 = true))
    (c3500 : (z 221 = true))
    (c3508 : ¬ (z 273 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    : ¬ (z 223 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit171 : (z 171 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3507
  have unit221 : (z 221 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3500
  have unit273 : ¬ (z 273 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3508
  simpa [unit273, unit171, unit221, negated] using c888

theorem derive51_3514 (z : ℕ → Bool)
    (c3507 : (z 171 = true))
    (c3506 : (z 222 = true))
    (c3499 : ¬ (z 170 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    : ¬ (z 172 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit171 : (z 171 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3507
  have unit222 : (z 222 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3506
  have unit170 : ¬ (z 170 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3499
  simpa [unit170, unit171, unit222, negated] using c881

theorem derive51_3515 (z : ℕ → Bool)
    (c3510 : (z 243 = true))
    (c3505 : (z 294 = true))
    (c3503 : (z 245 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    : (z 242 = true) := by
  by_contra negated
  have unit243 : (z 243 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3510
  have unit294 : (z 294 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit245 : (z 245 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3503
  simpa [unit243, negated, unit294, unit245] using c2897

theorem derive51_3516 (z : ℕ → Bool)
    (c3510 : (z 243 = true))
    (c3504 : ¬ (z 295 = true))
    (c3353 : ¬ (z 309 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    : (z 293 = true) := by
  by_contra negated
  have unit243 : (z 243 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3510
  have unit295 : ¬ (z 295 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3504
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  simpa [unit309, negated, unit295, unit243] using c1943

theorem derive51_3517 (z : ℕ → Bool)
    (c3510 : (z 243 = true))
    (c3509 : (z 192 = true))
    (c3502 : ¬ (z 193 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    : ¬ (z 191 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit243 : (z 243 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3510
  have unit192 : (z 192 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3509
  have unit193 : ¬ (z 193 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3502
  simpa [unit193, unit192, unit243, negated] using c1932

theorem derive51_3518 (z : ℕ → Bool)
    (c3511 : (z 244 = true))
    (c3495 : (z 195 = true))
    (c3517 : ¬ (z 191 = true))
    (c3032 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 195 = true))
    : ¬ (z 190 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit244 : (z 244 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3511
  have unit195 : (z 195 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3495
  have unit191 : ¬ (z 191 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3517
  simpa [unit191, negated, unit244, unit195] using c3032

theorem derive51_3519 (z : ℕ → Bool)
    (c3512 : ¬ (z 274 = true))
    (c3508 : ¬ (z 273 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    : (z 275 = true) := by
  by_contra negated
  have unit274 : ¬ (z 274 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3512
  have unit273 : ¬ (z 273 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3508
  simpa [unit274, unit273, negated] using c941

theorem derive51_3520 (z : ℕ → Bool)
    (c3513 : ¬ (z 223 = true))
    (c3506 : (z 222 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    : ¬ (z 224 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit223 : ¬ (z 223 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3513
  have unit222 : (z 222 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3506
  simpa [unit223, unit222, negated] using c934

theorem derive51_3521 (z : ℕ → Bool)
    (c3513 : ¬ (z 223 = true))
    (c3520 : ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    : (z 225 = true) := by
  by_contra negated
  have unit223 : ¬ (z 223 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3513
  have unit224 : ¬ (z 224 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3520
  simpa [unit224, unit223, negated] using c983

theorem derive51_3522 (z : ℕ → Bool)
    (c3514 : ¬ (z 172 = true))
    (c3507 : (z 171 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    : ¬ (z 173 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit172 : ¬ (z 172 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3514
  have unit171 : (z 171 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3507
  simpa [unit172, unit171, negated] using c926

theorem derive51_3523 (z : ℕ → Bool)
    (c3515 : (z 242 = true))
    (c3352 : ¬ (z 308 = true))
    (c3505 : (z 294 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    : ¬ (z 292 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit242 : (z 242 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3515
  have unit308 : ¬ (z 308 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3352
  have unit294 : (z 294 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  simpa [unit308, unit242, negated, unit294] using c1896

theorem derive51_3524 (z : ℕ → Bool)
    (c3516 : (z 293 = true))
    (c3510 : (z 243 = true))
    (c3515 : (z 242 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    : (z 241 = true) := by
  by_contra negated
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3516
  have unit243 : (z 243 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3510
  have unit242 : (z 242 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3515
  simpa [negated, unit242, unit293, unit243] using c1889

theorem derive51_3525 (z : ℕ → Bool)
    (c3516 : (z 293 = true))
    (c3523 : ¬ (z 292 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    : ¬ (z 291 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit293 : (z 293 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3516
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3523
  simpa [unit292, negated, unit293] using c1842

theorem derive51_3526 (z : ℕ → Bool)
    (c3518 : ¬ (z 190 = true))
    (c3517 : ¬ (z 191 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    : (z 189 = true) := by
  by_contra negated
  have unit190 : ¬ (z 190 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3518
  have unit191 : ¬ (z 191 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3517
  simpa [unit190, negated, unit191] using c1825

theorem derive51_3527 (z : ℕ → Bool)
    (c3519 : (z 275 = true))
    (c3520 : ¬ (z 224 = true))
    (c3512 : ¬ (z 274 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    : ¬ (z 276 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit275 : (z 275 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3519
  have unit224 : ¬ (z 224 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3520
  have unit274 : ¬ (z 274 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3512
  simpa [unit224, unit274, unit275, negated] using c994

theorem derive51_3528 (z : ℕ → Bool)
    (c3521 : (z 225 = true))
    (c3353 : ¬ (z 309 = true))
    (c3519 : (z 275 = true))
    (c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    : ¬ (z 277 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit225 : (z 225 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3521
  have unit309 : ¬ (z 309 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3353
  have unit275 : (z 275 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3519
  simpa [unit309, unit225, unit275, negated] using c1046

theorem derive51_3529 (z : ℕ → Bool)
    (c3522 : ¬ (z 173 = true))
    (c3514 : ¬ (z 172 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    : (z 174 = true) := by
  by_contra negated
  have unit173 : ¬ (z 173 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3522
  have unit172 : ¬ (z 172 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3514
  simpa [unit173, unit172, negated] using c975

theorem derive51_3530 (z : ℕ → Bool)
    (c3524 : (z 241 = true))
    (c3518 : ¬ (z 190 = true))
    (c3515 : (z 242 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    : (z 240 = true) := by
  by_contra negated
  have unit241 : (z 241 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3524
  have unit190 : ¬ (z 190 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3518
  have unit242 : (z 242 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3515
  simpa [unit190, negated, unit241, unit242] using c1836

theorem derive51_3531 (z : ℕ → Bool)
    (c3525 : ¬ (z 291 = true))
    (c3523 : ¬ (z 292 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    : (z 290 = true) := by
  by_contra negated
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3525
  have unit292 : ¬ (z 292 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3523
  simpa [unit291, negated, unit292] using c1791

theorem derive51_3532 (z : ℕ → Bool)
    (c3525 : ¬ (z 291 = true))
    (c3524 : (z 241 = true))
    (c3526 : (z 189 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    : ¬ (z 239 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3525
  have unit241 : (z 241 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3524
  have unit189 : (z 189 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3526
  simpa [unit291, unit189, negated, unit241] using c1788

theorem derive51_3533 (z : ℕ → Bool)
    (c3527 : ¬ (z 276 = true))
    (c3528 : ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    : (z 278 = true) := by
  by_contra negated
  have unit276 : ¬ (z 276 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3527
  have unit277 : ¬ (z 277 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3528
  simpa [unit277, unit276, negated] using c1091

theorem derive51_3534 (z : ℕ → Bool)
    (c3529 : (z 174 = true))
    (c3527 : ¬ (z 276 = true))
    (c3520 : ¬ (z 224 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    : (z 226 = true) := by
  by_contra negated
  have unit174 : (z 174 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3529
  have unit276 : ¬ (z 276 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3527
  have unit224 : ¬ (z 224 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3520
  simpa [unit276, unit224, negated, unit174] using c1035
