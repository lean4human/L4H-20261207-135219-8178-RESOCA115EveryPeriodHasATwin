import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3449 (z : ℕ → Bool)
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
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c3446 : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c3448 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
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
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1797 : (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 322 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg2] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit345] using c46
  have unit177 : (z 177 = true) := by
    simpa [neg1, neg2] using c3441
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, neg2] using c3444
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
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, unit233, neg2] using c3446
  have unit236 : (z 236 = true) := by
    simpa [unit234, unit233] using c3316
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg0, neg1, neg2] using c3448
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit290 : (z 290 = true) := by
    simpa [unit232, unit289, unit288] using c195
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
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
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit235, unit236, unit293] using c389
  have unit295 : (z 295 = true) := by
    simpa [unit237, unit294, unit293] using c445
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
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
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit345, unit328] using c2097
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit251, unit306, neg2] using c3290
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit345, unit311] using c1348
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit345, unit322] using c1797
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit320] using c1740
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit344, unit316, unit318] using c1593
  simpa [unit261, unit260, unit262] using c1633

theorem derive57_3450 (z : ℕ → Bool)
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
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c3449 : ¬ (z 176 = true) ∨ ¬ (z 178 = true) ∨ (z 343 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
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
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1797 : (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 322 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : ¬ (z 178 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg1] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg1, unit345] using c46
  have unit177 : (z 177 = true) := by
    simpa [neg0, neg1] using c3441
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg1] using c3444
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
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, neg1] using c3449
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit176, unit177, neg0] using c281
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit176, unit234, unit233] using c237
  have unit236 : (z 236 = true) := by
    simpa [unit234, unit233] using c3316
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit290 : (z 290 = true) := by
    simpa [unit232, unit289, unit288] using c195
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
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
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit235, unit236, unit293] using c389
  have unit295 : (z 295 = true) := by
    simpa [unit237, unit294, unit293] using c445
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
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
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit345, unit328] using c2097
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit251, unit306, neg1] using c3290
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit345, unit311] using c1348
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit345, unit322] using c1797
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit320] using c1740
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit344, unit316, unit318] using c1593
  simpa [unit261, unit260, unit262] using c1633

theorem derive57_3451 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c2790 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2793 : (z 344 = true) ∨ (z 340 = true) ∨ (z 342 = true) ∨ ¬ (z 284 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2694 : (z 282 = true) ∨ (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 340 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2640 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2490 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 277 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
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
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c989 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 249 = true))
    (c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1045 : (z 249 = true) ∨ (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1797 : (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 322 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : (z 232 = true) ∨ (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit233 : (z 233 = true) := by
    simpa [neg1, neg2] using c283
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
  have unit236 : (z 236 = true) := by
    simpa [neg1, unit233] using c3316
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg0, unit233] using c184
  have unit290 : (z 290 = true) := by
    simpa [neg0, unit289, unit288] using c195
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit231, unit230, unit287] using c88
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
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
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg2, unit236, unit293] using c389
  have unit295 : (z 295 = true) := by
    simpa [unit237, unit294, unit293] using c445
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, unit341] using c2744
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : (z 338 = true) := by
    simpa [unit282, unit339, unit340] using c2694
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit281, unit338] using c2640
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, unit281] using c2584
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit238, unit239, unit296] using c539
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit279, unit278, unit335] using c2490
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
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
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit247, unit248, unit305] using c989
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit345, unit328] using c2097
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit306 : (z 306 = true) := by
    simpa [unit344, unit304, unit248] using c993
  have unit307 : (z 307 = true) := by
    simpa [unit249, unit306, unit305] using c1045
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit269, unit326] using c2040
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit251, unit306, neg3] using c3290
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit267, unit266, unit323] using c1890
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit253, unit254, unit311] using c1289
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit345, unit311] using c1348
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit345, unit322] using c1797
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit344, unit263, unit321] using c1746
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit264, unit263, unit320] using c1740
  have unit314 : (z 314 = true) := by
    simpa [unit256, unit313, unit312] using c1395
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit344, unit316, unit318] using c1593
  simpa [unit261, unit260, unit262] using c1633

theorem derive57_3452 (z : ℕ → Bool)
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    : ¬ (z 278 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 280 = true) ∨ (z 281 = true) ∨ (z 336 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit279 : (z 279 = true) := by
    simpa [neg0, neg2] using c2534
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg4, neg0, neg2] using c2538
  have unit223 : (z 223 = true) := by
    simpa [neg3, neg2, unit279] using c2587
  have unit224 : (z 224 = true) := by
    simpa [unit223, neg1] using c2626
  simpa [unit222, unit223, neg2, unit224] using c2581

theorem derive57_3453 (z : ℕ → Bool)
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c3409 : (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    : (z 121 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 180 = true) ∨ (z 179 = true) ∨ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg0, neg2] using c318
  have unit123 : (z 123 = true) := by
    simpa [neg0, neg2] using c3409
  have unit181 : (z 181 = true) := by
    simpa [neg5, neg4, unit123] using c427
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, neg3] using c423
  simpa [unit124, neg1, unit181, neg3] using c479

theorem derive57_3454 (z : ℕ → Bool)
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c3453 : (z 121 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 180 = true) ∨ (z 179 = true) ∨ (z 237 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c3144 : ¬ (z 301 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 345 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg20] using c3450
  have unit180 : (z 180 = true) := by
    simpa [neg15, unit178] using c375
  have unit177 : (z 177 = true) := by
    simpa [unit178, neg15] using c325
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, neg18] using c279
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg14, neg16, neg1] using c535
  have unit121 : (z 121 = true) := by
    simpa [unit182, unit120, unit180, neg15, neg17] using c3453
  have unit239 : (z 239 = true) := by
    simpa [neg16, neg17] using c483
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, neg13, neg16] using c3150
  have unit242 : (z 242 = true) := by
    simpa [unit241, neg1] using c633
  have unit298 : (z 298 = true) := by
    simpa [neg13, neg14] using c591
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, neg13, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit345 : (z 345 = true) := by
    simpa [neg20] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg20, unit345] using c46
  have unit123 : (z 123 = true) := by
    simpa [neg15, unit180, neg0] using c428
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, neg0] using c526
  have unit124 : (z 124 = true) := by
    simpa [unit182, neg0, unit180] using c479
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit123] using c368
  have unit65 : ¬ (z 65 = true) := by
    simpa [neg15, unit121, unit123] using c372
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit125 : (z 125 = true) := by
    simpa [unit124, neg0, unit123] using c474
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit178, unit120, unit122] using c322
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c359
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit123] using c415
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit126 : (z 126 = true) := by
    simpa [unit68, unit125, unit124] using c521
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit183, unit69, unit125] using c572
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit127, unit183, unit184] using c628
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit185, unit241, unit242] using c686
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit130 : (z 130 = true) := by
    simpa [unit186, unit128, unit72] using c719
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit188 : (z 188 = true) := by
    simpa [unit244, unit186, unit130] using c777
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit301, neg15, neg17, neg13, neg14, neg16, unit245, neg19, unit177, neg18, neg12, neg11, neg9, neg2, neg3, neg10, unit345, neg4, neg5, neg7, neg8, neg6, unit344] using c3144
  simpa [unit302, unit244, unit246, unit188] using c835

theorem derive57_3455 (z : ℕ → Bool)
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c3454 : ¬ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c3452 : ¬ (z 278 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 280 = true) ∨ (z 281 = true) ∨ (z 336 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c3453 : (z 121 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 180 = true) ∨ (z 179 = true) ∨ (z 237 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3408 : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c3175 : ¬ (z 223 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 281 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c3167 : ¬ (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ (z 223 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c3329 : ¬ (z 122 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true))
    (c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3144 : ¬ (z 301 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 345 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c3149 : (z 241 = true) ∨ ¬ (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 298 = true) ∨ (z 297 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c819 : (z 188 = true) ∨ (z 130 = true) ∨ (z 132 = true) ∨ ¬ (z 74 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3203 : ¬ (z 253 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c2679 : (z 168 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2619 : (z 224 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c3182 : ¬ (z 220 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 222 = true) ∨ (z 278 = true) ∨ (z 223 = true))
    (c2570 : (z 109 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c1071 : (z 79 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2527 : (z 279 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2370 : (z 105 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1269 : (z 197 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 83 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1321 : (z 84 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2016 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1509 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2027 : (z 269 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 155 = true))
    (c2961 : ¬ (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 156 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1565 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 90 = true))
    (c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1920 : (z 96 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 154 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1621 : (z 90 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1872 : (z 209 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1724 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 148 = true))
    : ¬ (z 122 = true) ∨ (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg13, neg15, neg1] using c535
  have unit172 : (z 172 = true) := by
    simpa [neg9, neg8] using c22
  have unit171 : (z 171 = true) := by
    simpa [neg2, neg9, unit172] using c2828
  have unit225 : (z 225 = true) := by
    simpa [neg3, neg2] using c2725
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg1, unit225, unit171, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3454
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg16, neg14, unit181] using c427
  have unit280 : (z 280 = true) := by
    simpa [neg5, neg4] using c2633
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit225, unit280, neg5, neg7] using c3452
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, neg7, neg6] using c2495
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, neg6] using c2442
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg19] using c3450
  have unit177 : (z 177 = true) := by
    simpa [unit178, neg14] using c325
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, neg17] using c279
  have unit180 : (z 180 = true) := by
    simpa [neg14, unit178] using c375
  have unit121 : (z 121 = true) := by
    simpa [unit182, unit120, unit180, neg14, neg16] using c3453
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit115 : (z 115 = true) := by
    simpa [unit119, neg8, neg10, unit120, neg11, neg17] using c3408
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg9, unit115] using c2823
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit170, unit225, neg3, neg5] using c3175
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, neg5, unit280] using c2587
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit333, unit277, unit278, unit223] using c3167
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, neg11] using c3325
  have unit239 : (z 239 = true) := by
    simpa [neg15, neg16] using c483
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, neg12, neg15] using c3150
  have unit242 : (z 242 = true) := by
    simpa [unit241, neg1] using c633
  have unit298 : (z 298 = true) := by
    simpa [neg12, neg13] using c591
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, neg12, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit345 : (z 345 = true) := by
    simpa [neg19] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg19, unit345] using c46
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit178, unit120, neg0] using c322
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, neg0] using c418
  have unit65 : (z 65 = true) := by
    simpa [unit123, neg0, unit121] using c371
  have unit126 : (z 126 = true) := by
    simpa [neg0, unit121, unit123, unit182, unit120, unit178] using c3329
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, neg0] using c365
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit64, unit65] using c310
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c410
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit183, unit125] using c574
  have unit184 : (z 184 = true) := by
    simpa [neg1, unit182, unit126] using c577
  have unit68 : (z 68 = true) := by
    simpa [unit124, unit125, unit126] using c520
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit64] using c259
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, unit119] using c216
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit241, unit127, unit183] using c630
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit184, unit126] using c624
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit125] using c515
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit185, unit241, unit242] using c686
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c560
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c609
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, unit116] using c64
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit185, unit71, unit127] using c672
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit128] using c665
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit301, neg14, neg16, neg12, neg13, neg15, unit245, neg18, unit177, neg17, neg11, neg10, neg8, unit225, unit171, neg9, unit345, neg3, neg4, neg6, neg7, neg5, unit344] using c3144
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit241, unit246, unit245, unit298, neg12, neg19, unit345] using c3149
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, unit170] using c2766
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg2, unit113, unit171] using c2772
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit132 : (z 132 = true) := by
    simpa [unit188, unit130, unit74] using c819
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit344, unit248, unit304] using c996
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit303, unit305, unit306, unit248, unit344] using c3203
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit168, neg3, unit225] using c2679
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  have unit191 : (z 191 = true) := by
    simpa [unit247, unit189, unit133] using c927
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit166 : (z 166 = true) := by
    simpa [unit224, unit168, unit110] using c2619
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit249 : (z 249 = true) := by
    simpa [unit305, unit247, unit191] using c985
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit167, unit222, unit278, unit223] using c3182
  have unit165 : (z 165 = true) := by
    simpa [unit109, unit166, unit167] using c2570
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit137 : (z 137 = true) := by
    simpa [unit79, unit136, unit135] using c1071
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit221 : (z 221 = true) := by
    simpa [unit279, unit223, unit165] using c2527
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit222, unit166] using c2523
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit164] using c2466
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit137] using c1115
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit162 : (z 162 = true) := by
    simpa [unit106, unit163, unit164] using c2420
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c2410
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c2359
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit251] using c3288
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit194, unit80, unit136] using c1122
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit161 : (z 161 = true) := by
    simpa [unit105, unit162, unit163] using c2370
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit217 : (z 217 = true) := by
    simpa [unit275, unit219, unit161] using c2327
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit218, unit162] using c2323
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit161] using c2316
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit139, unit195, unit196] using c1228
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit103, unit104] using c2260
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit103] using c2209
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit139, unit83] using c1269
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit158] using c2166
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit142 : (z 142 = true) := by
    simpa [unit84, unit141, unit140] using c1321
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit272, unit158, unit216] using c2180
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2110
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2059
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit155] using c2016
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c1960
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit257, unit143, unit199] using c1430
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit145 : (z 145 = true) := by
    simpa [unit87, unit144, unit143] using c1471
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit87, unit86] using c1460
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit213, unit271, unit270] using c2087
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit212, unit156] using c2023
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c1909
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
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit211 : (z 211 = true) := by
    simpa [unit269, unit213, unit155] using c2027
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit212, unit213, unit156] using c2961
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, unit345] using c3189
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
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit152 : (z 152 = true) := by
    simpa [unit96, unit153, unit154] using c1920
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit148 : (z 148 = true) := by
    simpa [unit90, unit147, unit146] using c1621
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit260, unit204] using c1635
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit209, unit95, unit153] using c1872
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c1818
  simpa [unit150, unit149, unit206, unit148] using c1724

theorem derive57_3456 (z : ℕ → Bool)
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c522 : (z 182 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c3404 : ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true) ∨ (z 185 = true) ∨ (z 123 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    : ¬ (z 126 = true) ∨ (z 185 = true) ∨ (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ (z 240 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit184 : (z 184 = true) := by
    simpa [neg8, neg7, neg0] using c577
  have unit68 : ¬ (z 68 = true) := by
    simpa [neg7, neg4, neg0] using c522
  have unit125 : (z 125 = true) := by
    simpa [neg4, neg0] using c518
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg1, unit184] using c676
  have unit127 : (z 127 = true) := by
    simpa [neg1, unit184, neg5] using c629
  have unit67 : (z 67 = true) := by
    simpa [neg6, neg4, unit125] using c470
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg3, unit186, neg2] using c777
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit184, neg0] using c624
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c510
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit130, unit125, unit128, unit127, neg0, neg1, neg6] using c3404
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c559
  have unit71 : (z 71 = true) := by
    simpa [unit129, unit128, unit127] using c671
  simpa [unit69, unit70, unit127, unit71] using c615

theorem derive57_3457 (z : ℕ → Bool)
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 247 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit190 : (z 190 = true) := by
    simpa [neg1, neg0] using c926
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg3, neg1, neg0] using c930
  have unit132 : (z 132 = true) := by
    simpa [neg4, neg1, unit190] using c878
  simpa [unit133, unit132, neg1, neg2] using c874

theorem derive57_3458 (z : ℕ → Bool)
    (c3457 : ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c866 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 74 = true))
    (c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true))
    (c966 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 76 = true))
    (c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c3151 : ¬ (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true) ∨ (z 136 = true) ∨ ¬ (z 78 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c3195 : (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c3155 : ¬ (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 251 = true) ∨ (z 250 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 130 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg5, neg6, neg12, neg13] using c3457
  have unit345 : (z 345 = true) := by
    simpa [neg14] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg14, unit345] using c46
  have unit132 : (z 132 = true) := by
    simpa [neg13, neg5, neg0] using c878
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg0] using c976
  have unit133 : (z 133 = true) := by
    simpa [unit191, neg0, neg5] using c929
  have unit74 : (z 74 = true) := by
    simpa [neg7, neg6, unit132] using c820
  have unit134 : (z 134 = true) := by
    simpa [unit133, neg0, unit132] using c924
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit75 : (z 75 = true) := by
    simpa [unit74, neg6, neg2] using c816
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit132, unit74] using c866
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit133, unit75] using c916
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit134, unit76] using c966
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit191, unit77, unit133] using c972
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit136, unit192, unit193] using c1078
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, neg4, neg3] using c1136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit254 : (z 254 = true) := by
    simpa [neg9, unit252] using c1233
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit195, unit137, unit136, unit78] using c3151
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit139, unit195, unit196] using c1228
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, neg9, unit254] using c1286
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, neg1] using c1446
  have unit259 : (z 259 = true) := by
    simpa [unit198, unit256, unit257, neg8, neg0, neg10, neg11, neg12, unit345, unit344] using c3195
  simpa [unit259, unit315, unit257, unit256, unit199] using c3155

theorem derive57_3459 (z : ℕ → Bool)
    (c3155 : ¬ (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    : ¬ (z 259 = true) ∨ (z 315 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c3155
  have unit258 : (z 258 = true) := by
    simpa [neg3, neg0] using c1484
  have unit198 : (z 198 = true) := by
    simpa [neg2, unit199] using c1325
  have unit200 : (z 200 = true) := by
    simpa [neg4, neg3, unit258] using c1436
  simpa [unit199, unit198, unit200] using c1376

theorem derive57_3460 (z : ℕ → Bool)
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    : ¬ (z 262 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 201 = true) ∨ (z 318 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit261 : (z 261 = true) := by
    simpa [neg1, neg0] using c1634
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, neg1, neg0] using c1638
  have unit203 : (z 203 = true) := by
    simpa [neg4, neg1, unit261] using c1586
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, neg1] using c1582
  simpa [unit202, neg2, unit203] using c1526

theorem derive57_3461 (z : ℕ → Bool)
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg0, neg1] using c1742
  simpa [unit321, neg0, neg2] using c1791

theorem derive57_3462 (z : ℕ → Bool)
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c3460 : ¬ (z 262 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 201 = true) ∨ (z 318 = true) ∨ (z 259 = true))
    : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg0, neg1] using c1376
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, neg6, neg5] using c1436
  have unit201 : (z 201 = true) := by
    simpa [unit200, neg0] using c1425
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c1533
  simpa [neg2, unit260, unit201, neg3, neg4] using c3460

theorem derive57_3463 (z : ℕ → Bool)
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c3462 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true))
    (c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    : ¬ (z 198 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 249 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg5, neg0] using c1276
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg5] using c1225
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg8, neg9, unit196] using c1177
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg9, unit195] using c1126
  have unit135 : ¬ (z 135 = true) := by
    simpa [neg11, neg12, unit193] using c1027
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, neg10] using c1018
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit199 : (z 199 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg6, neg7] using c3462
  have unit141 : (z 141 = true) := by
    simpa [neg5, neg0, unit199] using c1328
  have unit142 : (z 142 = true) := by
    simpa [unit141, neg0, unit140] using c1324
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg7, unit142, neg0] using c1380
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, neg7, neg6] using c1436
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit260 : (z 260 = true) := by
    simpa [neg4, unit258] using c1533
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, unit260, neg2] using c1638
  have unit203 : (z 203 = true) := by
    simpa [neg4, unit260, neg1] using c1586
  simpa [unit204, unit203, unit260, unit202] using c1582

theorem derive57_3464 (z : ℕ → Bool)
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c3459 : ¬ (z 259 = true) ∨ (z 315 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c3461 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true))
    (c1798 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 320 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true))
    (c3463 : ¬ (z 198 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 249 = true) ∨ (z 191 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c3179 : (z 321 = true) ∨ (z 322 = true) ∨ ¬ (z 319 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true) ∨ (z 198 = true) ∨ (z 139 = true))
    (c3154 : (z 259 = true) ∨ (z 318 = true) ∨ (z 198 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 257 = true) ∨ (z 314 = true) ∨ (z 256 = true) ∨ ¬ (z 199 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1378 : (z 142 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit254 : (z 254 = true) := by
    simpa [neg9, neg1] using c1233
  have unit313 : (z 313 = true) := by
    simpa [neg4, neg5] using c1341
  have unit345 : (z 345 = true) := by
    simpa [neg10] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg10, unit345] using c46
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, neg0] using c1383
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg5, neg9, neg0] using c1285
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, neg4, unit313] using c1394
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit315, unit197, unit257, unit256] using c3459
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, unit345] using c3189
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit319 : (z 319 = true) := by
    simpa [unit317, unit316] using c3347
  have unit320 : (z 320 = true) := by
    simpa [unit319, neg8] using c3461
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg8, unit345, unit320] using c1798
  have unit263 : (z 263 = true) := by
    simpa [unit321, unit320, unit319] using c1745
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit319, unit320] using c1694
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit319, unit263] using c1689
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit261, unit262, unit318, unit259, unit197, unit257, unit256, neg1, neg2, neg3, neg6, neg7] using c3463
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c1275
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit139 : (z 139 = true) := by
    simpa [unit321, neg8, unit319, unit318, unit259, unit257, unit314, unit256, unit199, unit198] using c3179
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit259, unit318, unit198, unit262, unit257, unit314, unit256, unit199] using c3154
  have unit195 : (z 195 = true) := by
    simpa [neg9, unit197, unit139] using c1227
  have unit138 : (z 138 = true) := by
    simpa [neg2, unit195, unit196] using c1178
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit196, unit138] using c1224
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit142, unit198, unit199] using c1378
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit318, unit260, unit262] using c1638
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit260, unit261] using c1586
  simpa [unit204, unit203, unit260, unit202] using c1582

theorem derive57_3465 (z : ℕ → Bool)
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1528 : (z 145 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    : (z 200 = true) ∨ ¬ (z 204 = true) ∨ (z 260 = true) ∨ (z 201 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true) ∨ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit142 : (z 142 = true) := by
    simpa [neg0, neg4, neg6] using c1379
  have unit202 : (z 202 = true) := by
    simpa [neg3, neg0] using c1475
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg2, unit202, neg1] using c1580
  have unit203 : (z 203 = true) := by
    simpa [unit202, neg1] using c1576
  have unit145 : (z 145 = true) := by
    simpa [neg3, unit202, unit203] using c1528
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit202] using c1524
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c1468
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, neg4] using c1374
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1318
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1267
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, neg5] using c1224
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg11, unit139, neg7] using c1230
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  have unit193 : (z 193 = true) := by
    simpa [neg8, unit195] using c1125
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1117
  have unit135 : (z 135 = true) := by
    simpa [neg10, neg9, unit193] using c1028
  simpa [unit137, unit136, unit193, unit135] using c1074

theorem derive57_3466 (z : ℕ → Bool)
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c3465 : (z 200 = true) ∨ ¬ (z 204 = true) ∨ (z 260 = true) ∨ (z 201 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true) ∨ (z 253 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    : (z 315 = true) ∨ ¬ (z 261 = true) ∨ (z 317 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit197 : (z 197 = true) := by
    simpa [neg11, neg6, neg5] using c1286
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg0, neg4] using c1492
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg12, neg0, neg2] using c1543
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg12, neg9, unit314] using c1393
  have unit198 : (z 198 = true) := by
    simpa [unit256, neg5, neg6] using c1337
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg5] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg6, unit198] using c1281
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg5, unit197] using c1332
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, unit257, unit259] using c1485
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit204 : (z 204 = true) := by
    simpa [unit260, neg1, neg3] using c1636
  have unit200 : (z 200 = true) := by
    simpa [unit204, unit260, unit201, unit199, unit196, unit198, unit197, neg7, neg8, neg10, neg11] using c3465
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit256, unit198, unit200] using c1380
  have unit143 : (z 143 = true) := by
    simpa [unit201, unit200, unit199] using c1429
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1368
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1317
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit197] using c1274
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1218
  have unit195 : (z 195 = true) := by
    simpa [unit139, unit196, unit197] using c1228
  simpa [unit138, neg7, unit195, unit196] using c1178

theorem derive57_3467 (z : ℕ → Bool)
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c1497 : (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 316 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit345 : (z 345 = true) := by
    simpa [neg5] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg5, unit345] using c46
  have unit314 : (z 314 = true) := by
    simpa [neg0, unit345, neg1] using c1497
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit344, neg3, neg0] using c1446
  have unit256 : (z 256 = true) := by
    simpa [neg4, neg3, unit314] using c1394
  simpa [unit257, unit256, neg3, neg2] using c1390

theorem derive57_3468 (z : ℕ → Bool)
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3466 : (z 315 = true) ∨ ¬ (z 261 = true) ∨ (z 317 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1595 : (z 260 = true) ∨ (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 316 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1687 : (z 205 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    : ¬ (z 261 = true) ∨ (z 321 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit197 : (z 197 = true) := by
    simpa [neg12, neg7, neg6] using c1286
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg4, neg5] using c1492
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg13, neg10, unit314] using c1393
  have unit198 : (z 198 = true) := by
    simpa [unit256, neg6, neg7] using c1337
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg6, unit197] using c1332
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg6] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit345 : (z 345 = true) := by
    simpa [neg13] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg13, unit345] using c46
  have unit317 : (z 317 = true) := by
    simpa [neg4, neg0, neg2, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c3466
  have unit259 : (z 259 = true) := by
    simpa [unit317, unit314, unit345] using c3189
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg3, unit317] using c1642
  have unit260 : (z 260 = true) := by
    simpa [neg3, unit317, neg5] using c1595
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit258, unit259] using c1486
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit344, unit319, neg1] using c1743
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, unit260, neg2] using c1638
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit201] using c1426
  have unit205 : (z 205 = true) := by
    simpa [unit263, neg2, neg0] using c1687
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit205] using c1626
  simpa [unit203, unit202, unit259, unit201] using c1532

theorem derive57_3469 (z : ℕ → Bool)
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c1693 : (z 343 = true) ∨ (z 318 = true) ∨ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1798 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 320 = true))
    (c3468 : ¬ (z 261 = true) ∨ (z 321 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg2, neg3] using c1492
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg12, neg8, unit314] using c1393
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg4] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit345 : (z 345 = true) := by
    simpa [neg12] using c3414
  have unit320 : (z 320 = true) := by
    simpa [neg12, neg1, neg0] using c1693
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg10, unit345, unit320] using c1798
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit321, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg11, neg12] using c3468
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, neg0] using c1634
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c1583
  simpa [unit260, unit259, neg3, unit258] using c1540

theorem derive57_3471 (z : ℕ → Bool)
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1430 : (z 257 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    : ¬ (z 201 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 196 = true) ∨ (z 257 = true) ∨ ¬ (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) ∨ (z 249 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit200 : (z 200 = true) := by
    simpa [neg1, neg0] using c1426
  have unit143 : ¬ (z 143 = true) := by
    simpa [neg3, neg1, neg0] using c1430
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg5, neg4, unit200] using c1380
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1367
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, neg4] using c1324
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1268
  have unit195 : (z 195 = true) := by
    simpa [unit139, neg2, neg6] using c1228
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1217
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg7, unit195] using c1126
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, unit195] using c1174
  have unit135 : ¬ (z 135 = true) := by
    simpa [neg8, neg9, unit193] using c1027
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1118
  simpa [unit136, unit135, unit137] using c1067

theorem derive57_3472 (z : ℕ → Bool)
    (c3461 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true))
    (c3469 : ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    : (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit320 : (z 320 = true) := by
    simpa [neg1, neg10] using c3461
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3469
  simpa [unit262, neg0, neg1, unit320] using c1694

theorem derive57_3473 (z : ℕ → Bool)
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c3467 : ¬ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 343 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c3471 : ¬ (z 201 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 196 = true) ∨ (z 257 = true) ∨ ¬ (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) ∨ (z 249 = true) ∨ (z 191 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c3472 : (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ (z 312 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    : ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit197 : (z 197 = true) := by
    simpa [neg10, neg2, neg1] using c1286
  have unit345 : (z 345 = true) := by
    simpa [neg11] using c3414
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg0, neg1, neg5, neg6, neg11] using c3467
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit315, neg0] using c1492
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg11, neg6, unit314] using c1393
  have unit198 : (z 198 = true) := by
    simpa [unit256, neg1, neg2] using c1337
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg1] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg2, unit198] using c1281
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg1, unit197] using c1332
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit196, unit257, unit198, unit256, unit197, neg3, neg7, neg8] using c3471
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit201, unit257, unit258] using c1486
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, unit345] using c3189
  have unit319 : (z 319 = true) := by
    simpa [unit317, neg0] using c3347
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit315, neg0, neg1, neg2, neg3, neg4, neg6, neg8, neg9, neg10, neg11] using c3472
  simpa [unit317, neg0, unit318] using c1592

theorem derive57_3474 (z : ℕ → Bool)
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    : (z 196 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit195 : (z 195 = true) := by
    simpa [neg2, neg0] using c1175
  simpa [neg0, unit195, neg1] using c1226

theorem derive57_3475 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3457 : ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c3458 : ¬ (z 190 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 251 = true) ∨ (z 250 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 130 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 343 = true))
    (c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c3339 : ¬ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3464 : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c3473 : ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c3474 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    : (z 312 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 130 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit307 : (z 307 = true) := by
    simpa [neg8, neg7] using c1041
  have unit345 : (z 345 = true) := by
    simpa [neg12] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg12, unit345] using c46
  have unit248 : (z 248 = true) := by
    simpa [neg9, neg11] using c933
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg2, neg3, neg9, neg10] using c3457
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg9, unit248] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg8, unit307] using c1094
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg6, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [neg0, unit311] using c1341
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit313, neg1, unit251, unit250, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg12] using c3458
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg11, neg10, unit190] using c877
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, neg3] using c868
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit134, unit250, unit192, unit191] using c3339
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit254 : (z 254 = true) := by
    simpa [neg6, unit252] using c1233
  have unit255 : (z 255 = true) := by
    simpa [unit252, unit194, unit134, neg0, unit311, unit249, unit191, neg5, neg6, neg12] using c3464
  have unit197 : (z 197 = true) := by
    simpa [neg6, unit254, unit255] using c1286
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit255, unit254, unit194, unit192, unit313, neg0, unit249, unit191, neg5, neg6, neg12] using c3473
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit194] using c3474
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, unit198, unit254] using c1338
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, neg0, unit313] using c1394
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  simpa [unit315, unit314, unit316] using c1491

theorem derive57_3476 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c669 : (z 185 = true) ∨ (z 127 = true) ∨ (z 129 = true) ∨ ¬ (z 71 = true))
    (c3457 : ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c3393 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c3475 : (z 312 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 130 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c3339 : ¬ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3464 : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c3473 : ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c3474 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    : (z 130 = true) ∨ (z 322 = true) ∨ ¬ (z 128 = true) ∨ (z 127 = true) ∨ ¬ (z 186 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit307 : (z 307 = true) := by
    simpa [neg7, neg6] using c1041
  have unit248 : (z 248 = true) := by
    simpa [neg9, neg11] using c933
  have unit345 : (z 345 = true) := by
    simpa [neg12] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg12, unit345] using c46
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, neg10, neg4] using c779
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg0, neg4, neg2] using c724
  have unit131 : (z 131 = true) := by
    simpa [neg0, unit129] using c767
  have unit189 : (z 189 = true) := by
    simpa [unit187, neg4] using c3059
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg8, neg3, unit129] using c669
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit131, neg9, neg10] using c3457
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg9, unit248] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg7, unit307] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg5, unit309, unit310] using c1244
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit191, neg9, unit307, neg7, unit248] using c3393
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit312, unit189, unit131, neg0, neg1, neg5, neg6, neg7, neg9, neg10, neg11, neg12] using c3475
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit73] using c709
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit74, neg0, unit131] using c820
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit132, neg10, unit189] using c878
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c868
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit134, unit250, unit192, unit191] using c3339
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit254 : (z 254 = true) := by
    simpa [neg5, unit252] using c1233
  have unit255 : (z 255 = true) := by
    simpa [unit252, unit194, unit134, unit312, unit311, unit249, unit191, neg1, neg5, neg12] using c3464
  have unit197 : (z 197 = true) := by
    simpa [neg5, unit254, unit255] using c1286
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit255, unit254, unit194, unit192, unit313, unit312, unit249, unit191, neg1, neg5, neg12] using c3473
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit194] using c3474
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit312, unit198, unit254] using c1338
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  simpa [unit315, unit314, unit316] using c1491

theorem derive57_3477 (z : ℕ → Bool)
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    : ¬ (z 200 = true) ∨ (z 201 = true) ∨ ¬ (z 199 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg3, neg4, neg0] using c1380
  have unit143 : (z 143 = true) := by
    simpa [neg1, neg0, neg2] using c1429
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1368
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1317
  simpa [unit141, unit140, neg6, neg5] using c1274

theorem derive57_3478 (z : ℕ → Bool)
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c3194 : (z 253 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c3474 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c3471 : ¬ (z 201 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 196 = true) ∨ (z 257 = true) ∨ ¬ (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true) ∨ (z 249 = true) ∨ (z 191 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c3461 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c3477 : ¬ (z 200 = true) ∨ (z 201 = true) ∨ ¬ (z 199 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 197 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1528 : (z 145 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    : ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ (z 250 = true) ∨ (z 192 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 312 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit345 : (z 345 = true) := by
    simpa [neg11] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg11, unit345] using c46
  have unit251 : (z 251 = true) := by
    simpa [neg2, neg4] using c1083
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, neg9] using c1146
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg2, neg10, neg9] using c1094
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg8, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [neg6, unit311] using c1341
  have unit193 : (z 193 = true) := by
    simpa [neg3, neg5] using c1025
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg8, neg0, neg9, neg10, neg11] using c3194
  have unit197 : (z 197 = true) := by
    simpa [neg8, neg0, neg1] using c1286
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg2, neg3, unit194] using c1077
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit194] using c3474
  have unit139 : (z 139 = true) := by
    simpa [unit195, unit196, unit197] using c1228
  have unit198 : (z 198 = true) := by
    simpa [unit197, neg0, unit196] using c1282
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg6, unit198, neg0] using c1338
  have unit199 : (z 199 = true) := by
    simpa [unit198, neg1, unit197] using c1332
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, neg6, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg1] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit196, unit257, unit198, unit256, unit197, unit194, neg4, neg5] using c3471
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit201, unit257, unit258] using c1486
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, unit345] using c3189
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit319 : (z 319 = true) := by
    simpa [unit317, unit316] using c3347
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c1583
  have unit320 : (z 320 = true) := by
    simpa [unit319, neg7] using c3461
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit319, unit320] using c1694
  have unit204 : (z 204 = true) := by
    simpa [unit260, unit261, unit262] using c1636
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit199, unit256, unit198, unit139, unit197] using c3477
  have unit142 : (z 142 = true) := by
    simpa [unit200, unit199, unit198] using c1379
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit260, unit202, unit204] using c1580
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit204] using c1576
  have unit145 : (z 145 = true) := by
    simpa [unit201, unit202, unit203] using c1528
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit202] using c1524
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c1468
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit199] using c1374
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1318
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, unit196] using c1224
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  simpa [unit137, unit136, unit138] using c1117

theorem derive57_3479 (z : ℕ → Bool)
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c970 : (z 77 = true) ∨ (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 135 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c966 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true) ∨ (z 133 = true) ∨ ¬ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit78 : ¬ (z 78 = true) := by
    simpa [neg1, neg2, neg0] using c1022
  have unit135 : (z 135 = true) := by
    simpa [neg2, neg0] using c1018
  have unit77 : (z 77 = true) := by
    simpa [neg3, neg2, unit135] using c970
  have unit76 : (z 76 = true) := by
    simpa [neg4, unit77] using c910
  simpa [unit78, unit77, neg2, unit76] using c966

theorem derive57_3480 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2765 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 114 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c3183 : ¬ (z 165 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 112 = true) ∨ (z 168 = true) ∨ (z 223 = true))
    (c3182 : ¬ (z 220 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 222 = true) ∨ (z 278 = true) ∨ (z 223 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c3186 : ¬ (z 217 = true) ∨ ¬ (z 219 = true) ∨ (z 165 = true) ∨ (z 220 = true) ∨ (z 275 = true))
    (c3185 : (z 217 = true) ∨ ¬ (z 322 = true) ∨ (z 276 = true) ∨ (z 220 = true) ∨ ¬ (z 329 = true) ∨ (z 330 = true) ∨ (z 275 = true) ∨ (z 343 = true))
    (c3476 : (z 130 = true) ∨ (z 322 = true) ∨ ¬ (z 128 = true) ∨ (z 127 = true) ∨ ¬ (z 186 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c670 : (z 71 = true) ∨ (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 129 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c3392 : (z 189 = true) ∨ (z 188 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 69 = true) ∨ (z 127 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 186 = true) ∨ (z 185 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true))
    (c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c822 : (z 188 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c872 : (z 189 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c3479 : ¬ (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true) ∨ (z 133 = true) ∨ ¬ (z 75 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3464 : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c3478 : ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ (z 250 = true) ∨ (z 192 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 312 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true))
    : ¬ (z 125 = true) ∨ ¬ (z 186 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ (z 123 = true) ∨ ¬ (z 329 = true) ∨ (z 330 = true) ∨ (z 275 = true) ∨ ¬ (z 277 = true) ∨ (z 223 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) ∨ (z 278 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 120 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32⟩
  have unit307 : (z 307 = true) := by
    simpa [neg5, neg4] using c1041
  have unit248 : (z 248 = true) := by
    simpa [neg8, neg10] using c933
  have unit345 : (z 345 = true) := by
    simpa [neg32] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg32, unit345] using c46
  have unit67 : (z 67 = true) := by
    simpa [neg15, neg13, neg0] using c470
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg2, neg0] using c568
  have unit68 : (z 68 = true) := by
    simpa [neg2, neg0, neg13] using c521
  have unit128 : (z 128 = true) := by
    simpa [unit127, neg2] using c617
  have unit69 : (z 69 = true) := by
    simpa [unit68, neg0, unit67] using c516
  have unit66 : (z 66 = true) := by
    simpa [unit67, neg13, unit68] using c465
  have unit65 : (z 65 = true) := by
    simpa [neg14, unit66] using c360
  have unit63 : (z 63 = true) := by
    simpa [neg14, neg27, unit65] using c315
  have unit62 : (z 62 = true) := by
    simpa [unit63, neg31, neg14] using c265
  have unit61 : (z 61 = true) := by
    simpa [unit62, neg26, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg25, unit62] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, neg23, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, neg22, unit60] using c63
  have unit114 : (z 114 = true) := by
    simpa [unit58, neg24, unit59] using c11
  have unit113 : (z 113 = true) := by
    simpa [unit114, neg29, unit58] using c2815
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg30, unit113, neg29] using c2772
  have unit112 : (z 112 = true) := by
    simpa [unit113, neg21, unit114] using c2765
  have unit167 : (z 167 = true) := by
    simpa [neg12, unit169] using c2667
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit112, neg12, neg20] using c3183
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit167, neg11, neg28, neg20] using c3182
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, neg20, neg11] using c2529
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, neg28, neg19] using c2437
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit165, unit220, neg18] using c3186
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit217, unit276, unit220, neg16, neg17, neg18, neg32] using c3185
  have unit130 : (z 130 = true) := by
    simpa [unit322, unit128, unit127, neg1, neg3, neg4, neg5, neg6, neg8, neg9, neg10, neg32] using c3476
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit130] using c718
  have unit187 : (z 187 = true) := by
    simpa [neg7, neg6, unit129] using c727
  have unit71 : (z 71 = true) := by
    simpa [unit127, unit128, unit129] using c670
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg9, unit187] using c826
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit71] using c610
  have unit190 : (z 190 = true) := by
    simpa [unit189, neg9] using c875
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit189, neg9, neg8, unit307, neg5, unit248, unit128, unit69, unit127, neg1, neg6] using c3392
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit128, unit70] using c666
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit129, unit71] using c716
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit130, unit72] using c766
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit131, unit73] using c816
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg9, unit74, unit130] using c822
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit189, unit75, unit131] using c872
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit133, unit189, unit190] using c928
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg8, unit248] using c986
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit189] using c2958
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg5, unit307] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg3, unit309, unit310] using c1244
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit134, unit133, unit75] using c3479
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit136, unit192, unit193] using c1078
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit254 : (z 254 = true) := by
    simpa [neg3, unit252] using c1233
  have unit255 : (z 255 = true) := by
    simpa [unit252, unit194, unit134, unit312, unit311, unit249, unit191, unit322, neg3, neg32] using c3464
  simpa [unit254, unit255, unit250, unit192, unit249, unit191, unit312, unit322, neg3, unit307, neg5, neg32] using c3478

theorem derive57_3481 (z : ℕ → Bool)
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c3478 : ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ (z 250 = true) ∨ (z 192 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 312 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ (z 343 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c3459 : ¬ (z 259 = true) ∨ (z 315 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true))
    (c3195 : (z 198 = true) ∨ (z 256 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 322 = true) ∨ ¬ (z 190 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    : (z 192 = true) ∨ (z 194 = true) ∨ (z 250 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit251 : (z 251 = true) := by
    simpa [neg2, neg4] using c1083
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1, neg2, unit251] using c1136
  have unit254 : (z 254 = true) := by
    simpa [neg7, unit252] using c1233
  have unit307 : (z 307 = true) := by
    simpa [neg9, neg8] using c1041
  have unit345 : (z 345 = true) := by
    simpa [neg11] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg11, unit345] using c46
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg2, neg9, unit307] using c1094
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg7, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [neg3, unit311] using c1341
  have unit190 : (z 190 = true) := by
    simpa [neg5, neg0] using c975
  have unit193 : (z 193 = true) := by
    simpa [neg0, neg5] using c1025
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, neg2, neg0, neg4, neg5, neg3, neg6, neg7, unit307, neg9, neg11] using c3478
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg1, unit193] using c1126
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit311, neg7, unit255] using c1285
  have unit196 : (z 196 = true) := by
    simpa [unit195, neg1] using c1175
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit315, unit197, unit257, unit256] using c3459
  simpa [unit198, unit256, unit259, unit257, neg6, unit190, neg8, neg9, neg10, unit345, unit344] using c3195

theorem derive57_3482 (z : ℕ → Bool)
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c3464 : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c3473 : ¬ (z 316 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true) ∨ (z 194 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 313 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    : ¬ (z 193 = true) ∨ ¬ (z 192 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ (z 311 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit254 : (z 254 = true) := by
    simpa [neg9, neg2] using c1233
  have unit313 : (z 313 = true) := by
    simpa [neg5, neg4] using c1341
  have unit135 : (z 135 = true) := by
    simpa [neg7, neg1, neg0] using c1028
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg3, neg0] using c1126
  have unit136 : (z 136 = true) := by
    simpa [neg3, neg0, neg1] using c1079
  have unit196 : (z 196 = true) := by
    simpa [unit195, neg3] using c1175
  have unit134 : (z 134 = true) := by
    simpa [unit135, neg1, unit136] using c1023
  have unit255 : (z 255 = true) := by
    simpa [neg2, neg3, unit134, neg5, neg4, neg6, neg7, neg8, neg9, neg10] using c3464
  have unit197 : (z 197 = true) := by
    simpa [neg9, unit254, unit255] using c1286
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit255, unit254, neg3, neg1, unit313, neg5, neg6, neg7, neg8, neg9, neg10] using c3473
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg5, unit198, unit254] using c1338
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, neg5, unit313] using c1394
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  simpa [unit315, unit314, unit316] using c1491

theorem derive57_3483 (z : ℕ → Bool)
    (c3474 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ (z 194 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    : ¬ (z 197 = true) ∨ ¬ (z 195 = true) ∨ (z 135 = true) ∨ (z 194 = true) ∨ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit196 : (z 196 = true) := by
    simpa [neg0, neg3] using c3474
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg4, neg1, neg0] using c1230
  have unit138 : (z 138 = true) := by
    simpa [neg3, neg1, unit196] using c1178
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, neg1] using c1174
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1118
  simpa [unit136, neg2, unit137] using c1067

theorem derive57_3484 (z : ℕ → Bool)
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c3246 : ¬ (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) ∨ (z 135 = true) ∨ ¬ (z 77 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1070 : (z 79 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c1066 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 196 = true) ∨ (z 76 = true) ∨ ¬ (z 136 = true) ∨ (z 197 = true) ∨ ¬ (z 195 = true) ∨ (z 135 = true) ∨ (z 194 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit138 : (z 138 = true) := by
    simpa [neg6, neg4, neg0] using c1178
  have unit139 : (z 139 = true) := by
    simpa [neg3, neg0, neg4] using c1229
  have unit137 : (z 137 = true) := by
    simpa [unit138, neg4, unit139] using c1173
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit138, neg6, neg2, neg5] using c3246
  have unit80 : ¬ (z 80 = true) := by
    simpa [neg6, neg2, unit138] using c1122
  have unit79 : (z 79 = true) := by
    simpa [neg5, neg2, unit137] using c1070
  have unit78 : (z 78 = true) := by
    simpa [unit77, neg1] using c959
  simpa [unit80, unit79, neg2, unit78] using c1066

theorem derive57_3485 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3393 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 312 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3481 : (z 192 = true) ∨ (z 194 = true) ∨ (z 250 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 343 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true))
    (c3482 : ¬ (z 193 = true) ∨ ¬ (z 192 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ (z 311 = true) ∨ (z 312 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c3483 : ¬ (z 197 = true) ∨ ¬ (z 195 = true) ∨ (z 135 = true) ∨ (z 194 = true) ∨ (z 253 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c3464 : (z 255 = true) ∨ (z 252 = true) ∨ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 312 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 343 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c919 : (z 190 = true) ∨ (z 132 = true) ∨ (z 134 = true) ∨ ¬ (z 76 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c3459 : ¬ (z 259 = true) ∨ (z 315 = true) ∨ (z 197 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true))
    (c3189 : ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true) ∨ ¬ (z 345 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c3461 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ (z 322 = true))
    (c1798 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 320 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true))
    (c3484 : ¬ (z 196 = true) ∨ (z 76 = true) ∨ ¬ (z 136 = true) ∨ (z 197 = true) ∨ ¬ (z 195 = true) ∨ (z 135 = true) ∨ (z 194 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3462 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 262 = true) ∨ (z 318 = true) ∨ (z 259 = true) ∨ ¬ (z 257 = true) ∨ (z 256 = true))
    (c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c3257 : (z 137 = true) ∨ ¬ (z 141 = true) ∨ (z 197 = true) ∨ (z 138 = true) ∨ (z 193 = true) ∨ (z 135 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    : (z 194 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit307 : (z 307 = true) := by
    simpa [neg5, neg4] using c1041
  have unit248 : (z 248 = true) := by
    simpa [neg6, neg8] using c933
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg1, neg6, unit307, neg5, unit248] using c3393
  have unit345 : (z 345 = true) := by
    simpa [neg9] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg9, unit345] using c46
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1, neg6, unit248] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg5, unit307] using c1094
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg3, unit309, unit310] using c1244
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, unit250, unit251] using c1136
  have unit254 : (z 254 = true) := by
    simpa [neg3, unit252] using c1233
  have unit192 : (z 192 = true) := by
    simpa [neg0, unit250, unit312, unit249, neg1, neg2, neg3, neg4, neg5, neg6, neg9] using c3481
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg1, unit192] using c976
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg8, neg7, unit190] using c877
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit252, neg0, unit311, unit312, unit249, neg1, neg2, neg3, neg9] using c3482
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit249, neg1, unit193] using c1027
  have unit195 : (z 195 = true) := by
    simpa [neg0, unit193] using c1125
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit135, neg0, neg3] using c3483
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, neg3, unit254] using c1286
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit255, unit252, neg0, unit312, unit311, unit249, neg1, neg2, neg3, neg9] using c3464
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit190, unit132, unit134] using c919
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit315, unit197, unit257, unit256] using c3459
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit314, unit259, unit345] using c3189
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit319 : (z 319 = true) := by
    simpa [unit317, unit316] using c3347
  have unit320 : (z 320 = true) := by
    simpa [unit319, neg2] using c3461
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg2, unit345, unit320] using c1798
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit319, unit320] using c1694
  have unit263 : (z 263 = true) := by
    simpa [unit321, unit320, unit319] using c1745
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit319, unit263] using c1689
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit76, unit136, unit197, unit195, unit135, neg0] using c3484
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit252, neg0, unit196] using c1177
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit262, unit318, unit259, unit257, unit256] using c3462
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit198, unit199] using c1328
  have unit137 : (z 137 = true) := by
    simpa [unit141, unit197, unit138, unit193, unit135] using c3257
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit198, unit140] using c1324
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit256, unit142, unit198] using c1380
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit318, unit260, unit262] using c1638
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit260, unit261] using c1586
  simpa [unit204, unit203, unit260, unit202] using c1582

theorem derive57_3486 (z : ℕ → Bool)
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    : (z 135 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 136 = true) ∨ (z 191 = true) ∨ (z 247 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg0, neg2] using c1018
  have unit133 : (z 133 = true) := by
    simpa [unit134, neg0] using c967
  have unit189 : (z 189 = true) := by
    simpa [neg4, neg3, unit133] using c927
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit134, unit133, neg1] using c924
  simpa [unit132, neg5, unit189, neg1] using c878

theorem derive57_3487 (z : ℕ → Bool)
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c3331 : ¬ (z 129 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 68 = true) ∨ (z 126 = true) ∨ (z 185 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    : ¬ (z 129 = true) ∨ ¬ (z 127 = true) ∨ (z 67 = true) ∨ (z 126 = true) ∨ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit128 : (z 128 = true) := by
    simpa [neg1, neg0] using c668
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg4, neg1, neg0] using c672
  have unit68 : ¬ (z 68 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c3331
  have unit70 : (z 70 = true) := by
    simpa [neg3, neg1, unit128] using c620
  have unit69 : (z 69 = true) := by
    simpa [unit68, neg2] using c509
  simpa [unit71, unit70, neg1, unit69] using c616

theorem derive57_3488 (z : ℕ → Bool)
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c3486 : (z 135 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 136 = true) ∨ (z 191 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true))
    (c619 : (z 184 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 70 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    : ¬ (z 136 = true) ∨ ¬ (z 194 = true) ∨ (z 250 = true) ∨ (z 191 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 247 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg2, neg0, neg1] using c1080
  have unit190 : (z 190 = true) := by
    simpa [neg3, unit192] using c975
  have unit135 : (z 135 = true) := by
    simpa [unit190, neg0, neg3, neg8, neg9] using c3486
  have unit133 : (z 133 = true) := by
    simpa [neg3, unit190, neg4] using c929
  have unit132 : (z 132 = true) := by
    simpa [neg9, neg4, unit190] using c878
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit135] using c968
  have unit77 : ¬ (z 77 = true) := by
    simpa [neg3, unit133, unit135] using c972
  have unit131 : (z 131 = true) := by
    simpa [unit132, neg4, unit133] using c873
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit192, unit134, neg0] using c1022
  have unit76 : (z 76 = true) := by
    simpa [unit77, unit78] using c959
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit77, unit76, unit133] using c916
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit75, unit76] using c860
  have unit130 : (z 130 = true) := by
    simpa [unit74, unit131, unit132] using c820
  have unit73 : (z 73 = true) := by
    simpa [unit74, unit75] using c809
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg5, unit130] using c718
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit74, unit73, unit130] using c766
  have unit70 : ¬ (z 70 = true) := by
    simpa [neg6, neg7, unit128] using c619
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit72] using c659
  simpa [unit72, unit71, unit73] using c710

theorem derive57_3489 (z : ℕ → Bool)
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c3485 : (z 194 = true) ∨ (z 191 = true) ∨ (z 322 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c3488 : ¬ (z 136 = true) ∨ ¬ (z 194 = true) ∨ (z 250 = true) ∨ (z 191 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c3339 : ¬ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    : (z 191 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 322 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit307 : (z 307 = true) := by
    simpa [neg8, neg7] using c1041
  have unit248 : (z 248 = true) := by
    simpa [neg9, neg11] using c933
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, neg9, unit248] using c986
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg8, unit307] using c1094
  have unit194 : (z 194 = true) := by
    simpa [neg0, neg3, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3485
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit195 : (z 195 = true) := by
    simpa [neg6, unit252, unit251] using c1187
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit251, unit195] using c1131
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit194, unit250, neg0, neg1, neg2, neg4, neg5, neg9, neg10] using c3488
  have unit192 : (z 192 = true) := by
    simpa [unit136, unit193, unit194] using c1078
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg0, unit192] using c976
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit194, unit250, unit192, neg0] using c3339
  have unit135 : (z 135 = true) := by
    simpa [neg0, unit192, unit193] using c1028
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg11, neg10, unit190] using c877
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c968
  simpa [unit133, unit132, unit134] using c917

theorem derive57_3490 (z : ℕ → Bool)
    (c3489 : (z 191 = true) ∨ ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 322 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ (z 343 = true))
    (c3386 : ¬ (z 191 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 189 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c3457 : ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    : ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 343 = true) ∨ (z 322 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit191 : (z 191 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg2] using c3489
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit191, neg0, neg9, neg10] using c3386
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit191, neg0, neg9, neg10] using c3457
  simpa [unit130, neg1, unit131] using c767

theorem derive57_3491 (z : ℕ → Bool)
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c3453 : (z 121 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 180 = true) ∨ (z 179 = true) ∨ (z 237 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3408 : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c3175 : ¬ (z 223 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 281 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c3455 : ¬ (z 122 = true) ∨ (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c3176 : ¬ (z 168 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ (z 226 = true))
    (c2679 : (z 168 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c3454 : ¬ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c3452 : ¬ (z 278 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 280 = true) ∨ (z 281 = true) ∨ (z 336 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c3167 : ¬ (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ (z 223 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3144 : ¬ (z 301 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 345 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true))
    (c3148 : ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ (z 241 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3149 : (z 241 = true) ∨ ¬ (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 298 = true) ∨ (z 297 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c3203 : ¬ (z 253 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c3456 : ¬ (z 126 = true) ∨ (z 185 = true) ∨ (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ (z 240 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c3480 : ¬ (z 125 = true) ∨ ¬ (z 186 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 243 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 64 = true) ∨ (z 123 = true) ∨ ¬ (z 329 = true) ∨ (z 330 = true) ∨ (z 275 = true) ∨ ¬ (z 277 = true) ∨ (z 223 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true) ∨ (z 278 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 120 = true) ∨ (z 343 = true))
    (c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2765 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 114 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c3183 : ¬ (z 165 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 112 = true) ∨ (z 168 = true) ∨ (z 223 = true))
    (c3182 : ¬ (z 220 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 222 = true) ∨ (z 278 = true) ∨ (z 223 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c3186 : ¬ (z 217 = true) ∨ ¬ (z 219 = true) ∨ (z 165 = true) ∨ (z 220 = true) ∨ (z 275 = true))
    (c3185 : (z 217 = true) ∨ ¬ (z 322 = true) ∨ (z 276 = true) ∨ (z 220 = true) ∨ ¬ (z 329 = true) ∨ (z 330 = true) ∨ (z 275 = true) ∨ (z 343 = true))
    (c3487 : ¬ (z 129 = true) ∨ ¬ (z 127 = true) ∨ (z 67 = true) ∨ (z 126 = true) ∨ (z 185 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c3490 : ¬ (z 189 = true) ∨ (z 129 = true) ∨ (z 343 = true) ∨ (z 322 = true) ∨ (z 184 = true) ∨ (z 126 = true) ∨ (z 253 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ (z 247 = true) ∨ (z 188 = true) ∨ (z 246 = true))
    : ¬ (z 245 = true) ∨ (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit225 : (z 225 = true) := by
    simpa [neg3, neg2] using c2725
  have unit172 : (z 172 = true) := by
    simpa [neg9, neg8] using c22
  have unit171 : (z 171 = true) := by
    simpa [neg2, neg9, unit172] using c2828
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg19] using c3450
  have unit177 : (z 177 = true) := by
    simpa [unit178, neg14] using c325
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, neg17] using c279
  have unit180 : (z 180 = true) := by
    simpa [neg14, unit178] using c375
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg13, neg15, neg1] using c535
  have unit121 : (z 121 = true) := by
    simpa [unit182, unit120, unit180, neg14, neg16] using c3453
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit115 : (z 115 = true) := by
    simpa [unit119, neg8, neg10, unit120, neg11, neg17] using c3408
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg9, unit115] using c2823
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit170, unit225, neg3, neg5] using c3175
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg17, unit120] using c223
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg11, unit119] using c173
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3455
  have unit64 : (z 64 = true) := by
    simpa [unit122, unit121, unit120] using c321
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit64, unit170, unit117, unit120, unit171, neg2, neg3] using c3176
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit168, neg3, unit225] using c2679
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg1, unit225, unit171, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3454
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg16, neg14, unit181] using c427
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit280 : (z 280 = true) := by
    simpa [neg5, neg4] using c2633
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit225, unit280, neg5, neg7] using c3452
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, neg7, neg6] using c2495
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, neg6] using c2442
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, neg5, unit280] using c2587
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit333, unit277, unit278, unit223] using c3167
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, neg11] using c3325
  have unit298 : (z 298 = true) := by
    simpa [neg12, neg13] using c591
  have unit239 : (z 239 = true) := by
    simpa [neg15, neg16] using c483
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, neg12, neg15] using c3150
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, neg12, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit345 : (z 345 = true) := by
    simpa [neg19] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg19, unit345] using c46
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, neg0, unit301] using c846
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit301, neg14, neg16, neg12, neg13, neg15, neg0, neg18, unit177, neg17, neg11, neg10, neg8, unit225, unit171, neg9, unit345, neg3, neg4, neg6, neg7, neg5, unit344] using c3144
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit301, unit241, unit246, neg0, neg19, unit345] using c3148
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit241, unit246, neg0, unit298, neg12, neg19, unit345] using c3149
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, neg0] using c884
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, neg0] using c784
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit299, unit241, unit243] using c685
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit344, unit248, unit304] using c996
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit303, unit305, unit306, unit248, unit344] using c3203
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit185, unit188, unit244, unit124, unit183, unit123, unit182, neg1] using c3456
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit126, unit182, unit183] using c578
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit186, unit126, unit253, unit305, unit306, unit185, unit243, unit247, unit188, unit246, unit222, unit168, unit124, unit64, unit123, unit329, unit330, unit275, unit277, unit223, unit170, unit116, unit117, unit115, unit118, unit119, unit121, unit278, unit171, neg2, unit120, neg19] using c3480
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit181, unit123, unit125] using c469
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit67] using c3177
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
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit115, unit59] using c11
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit171, unit58] using c2815
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg2, unit113, unit171] using c2772
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit170, unit114] using c2765
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit112, unit168, unit223] using c3183
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit167, unit222, unit278, unit223] using c3182
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit223, unit222] using c2529
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit165, unit220, unit275] using c3186
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit217, unit276, unit220, unit329, unit330, unit275, neg19] using c3185
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit67, unit126, unit185] using c3487
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit129, unit185, unit186] using c728
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  simpa [unit189, unit129, neg19, unit322, unit184, unit126, unit253, unit305, unit306, unit247, unit188, unit246] using c3490

theorem derive57_3492 (z : ℕ → Bool)
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    : (z 184 = true) ∨ (z 245 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 242 = true) ∨ (z 300 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg0, neg2] using c626
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg2] using c3024
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit185, neg5, neg3] using c686
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg4, unit186, neg3] using c738
  simpa [unit244, unit243, neg1] using c783

theorem derive57_3493 (z : ℕ → Bool)
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3454 : ¬ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c3455 : ¬ (z 122 = true) ∨ (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c3491 : ¬ (z 245 = true) ∨ (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c3492 : (z 184 = true) ∨ (z 245 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 242 = true) ∨ (z 300 = true) ∨ (z 241 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    : (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit225 : (z 225 = true) := by
    simpa [neg2, neg1] using c2725
  have unit172 : (z 172 = true) := by
    simpa [neg8, neg7] using c22
  have unit171 : (z 171 = true) := by
    simpa [neg1, neg8, unit172] using c2828
  have unit298 : (z 298 = true) := by
    simpa [neg11, neg12] using c591
  have unit239 : (z 239 = true) := by
    simpa [neg14, neg15] using c483
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg18] using c3450
  have unit180 : (z 180 = true) := by
    simpa [neg13, unit178] using c375
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, neg11, neg14] using c3150
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, neg11, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg12, neg14, neg0] using c535
  have unit242 : (z 242 = true) := by
    simpa [unit241, neg0] using c633
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg0, unit225, unit171, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3454
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg15, neg13, unit181] using c427
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3455
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3491
  have unit184 : (z 184 = true) := by
    simpa [unit245, unit183, unit242, unit300, unit241] using c3492
  have unit126 : (z 126 = true) := by
    simpa [unit182, unit183, unit184] using c578
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit126] using c518
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit183, unit125] using c574
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit241, unit127, unit183] using c630
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit185, unit241, unit242] using c686
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  simpa [unit244, unit243, unit245] using c783

theorem derive57_3494 (z : ℕ → Bool)
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c480 : (z 238 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c3148 : ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ (z 241 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3137 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 239 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    : ¬ (z 240 = true) ∨ ¬ (z 301 = true) ∨ (z 300 = true) ∨ (z 241 = true) ∨ ¬ (z 239 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg7] using c3450
  have unit180 : (z 180 = true) := by
    simpa [neg5, unit178] using c375
  have unit345 : (z 345 = true) := by
    simpa [neg7] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg7, unit345] using c46
  have unit182 : (z 182 = true) := by
    simpa [neg6, neg4, neg0] using c536
  have unit183 : (z 183 = true) := by
    simpa [neg3, neg0, neg4] using c587
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg3, neg0] using c634
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg6, unit180, unit182] using c480
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit182] using c476
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg0, unit182] using c582
  have unit243 : (z 243 = true) := by
    simpa [unit242, neg3] using c683
  have unit123 : (z 123 = true) := by
    simpa [neg5, unit180, unit181] using c428
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit185 : (z 185 = true) := by
    simpa [unit127, unit184, unit183] using c629
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit186 : (z 186 = true) := by
    simpa [unit128, unit185, unit184] using c679
  have unit244 : (z 244 = true) := by
    simpa [neg2, unit242, unit186] using c735
  have unit245 : (z 245 = true) := by
    simpa [unit244, neg1, unit243] using c790
  have unit246 : (z 246 = true) := by
    simpa [unit244, neg1, neg3, unit245, neg7, unit345] using c3148
  simpa [unit242, unit243, neg1, neg4, neg6, unit246, unit245, unit345, unit344] using c3137

theorem derive57_3495 (z : ℕ → Bool)
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3494 : ¬ (z 240 = true) ∨ ¬ (z 301 = true) ∨ (z 300 = true) ∨ (z 241 = true) ∨ ¬ (z 239 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 343 = true))
    (c3493 : (z 240 = true) ∨ (z 227 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ (z 281 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    : (z 336 = true) ∨ (z 337 = true) ∨ (z 281 = true) ∨ (z 282 = true) ∨ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg4, neg6] using c2776
  have unit239 : (z 239 = true) := by
    simpa [neg12, neg13] using c483
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg16] using c3450
  have unit180 : (z 180 = true) := by
    simpa [neg11, unit178] using c375
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, neg9, neg12] using c3150
  have unit298 : (z 298 = true) := by
    simpa [neg9, neg10] using c591
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, neg9, unit298] using c644
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit301, unit300, unit241, unit239, neg11, neg12, neg16] using c3494
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit240, neg4, unit226, neg3, neg2, neg0, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16] using c3493
  simpa [neg0, unit335, neg1] using c2541

theorem derive57_3496 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3451 : (z 232 = true) ∨ (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c3494 : ¬ (z 240 = true) ∨ ¬ (z 301 = true) ∨ (z 300 = true) ∨ (z 241 = true) ∨ ¬ (z 239 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 343 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c3453 : (z 121 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 180 = true) ∨ (z 179 = true) ∨ (z 237 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c3408 : ¬ (z 119 = true) ∨ (z 115 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c3325 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2737 : (z 226 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true))
    (c3495 : (z 336 = true) ∨ (z 337 = true) ∨ (z 281 = true) ∨ (z 282 = true) ∨ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 237 = true) ∨ ¬ (z 176 = true) ∨ (z 234 = true) ∨ (z 343 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    : (z 237 = true) ∨ (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit233 : (z 233 = true) := by
    simpa [neg1, neg2] using c283
  have unit236 : (z 236 = true) := by
    simpa [neg1, unit233] using c3316
  have unit345 : (z 345 = true) := by
    simpa [neg3] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg3, unit345] using c46
  have unit232 : (z 232 = true) := by
    simpa [neg1, neg2, neg3] using c3451
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg1, unit233, unit232] using c240
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit344, unit236, unit292] using c396
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg2, unit291, unit292] using c344
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit232] using c134
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit176 : (z 176 = true) := by
    simpa [neg1, unit233, unit232] using c237
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg3] using c3450
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, unit236] using c434
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit293, neg2, neg0] using c385
  have unit239 : (z 239 = true) := by
    simpa [unit238, neg0] using c483
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, unit297, unit238] using c3150
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, unit176] using c279
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit173] using c22
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, unit342, unit341] using c2795
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit340, unit341] using c2742
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit301, unit300, unit241, unit239, unit179, unit238, neg3] using c3494
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit296, unit238, unit240] using c535
  have unit121 : (z 121 = true) := by
    simpa [unit182, unit120, unit180, unit179, neg0] using c3453
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit177, unit121] using c273
  have unit115 : (z 115 = true) := by
    simpa [unit119, unit173, unit174, unit120, unit175, unit176] using c3408
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit120, unit175] using c3325
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit285, unit171, unit172] using c2830
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit226, unit284, unit283] using c2737
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit339, unit225, unit283] using c2688
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit281, unit339, unit338] using c2645
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit281, unit282, unit227, unit173, unit228, unit174, unit175, unit297, unit296, unit179, unit238, neg0, unit176, neg1, neg3] using c3495
  simpa [neg3, unit280, unit336, unit338] using c2596

theorem derive57_3497 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c3451 : (z 232 = true) ∨ (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c240 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 232 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3496 : (z 237 = true) ∨ (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c3305 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c3203 : ¬ (z 253 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 344 = true))
    (c985 : (z 305 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1037 : (z 192 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c3192 : ¬ (z 308 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    : (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg2] using c3450
  have unit345 : (z 345 = true) := by
    simpa [neg2] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit345] using c46
  have unit233 : (z 233 = true) := by
    simpa [neg0, neg1] using c283
  have unit236 : (z 236 = true) := by
    simpa [neg0, unit233] using c3316
  have unit232 : (z 232 = true) := by
    simpa [neg0, neg1, neg2] using c3451
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, unit233, unit232] using c240
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg1, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit344, unit236, unit292] using c396
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit237 : (z 237 = true) := by
    simpa [neg0, neg1, neg2] using c3496
  have unit179 : (z 179 = true) := by
    simpa [neg1, unit236, unit237] using c386
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit238 : (z 238 = true) := by
    simpa [unit180, unit237, unit236] using c437
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit239 : (z 239 = true) := by
    simpa [unit181, unit238, unit237] using c487
  have unit296 : (z 296 = true) := by
    simpa [neg2, unit294, unit238] using c493
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit239] using c531
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit296, unit238] using c540
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit344, unit239, unit295] using c546
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit241 : (z 241 = true) := by
    simpa [unit183, unit240, unit239] using c587
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit299 : (z 299 = true) := by
    simpa [neg2, unit297, unit241] using c643
  have unit242 : (z 242 = true) := by
    simpa [unit184, unit241, unit240] using c637
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit345] using c3068
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, unit244, unit300] using c796
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit302, unit188, unit244] using c838
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit245] using c831
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit187] using c3305
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit344, unit248, unit304] using c996
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit303, unit305, unit306, unit248, unit344] using c3203
  have unit249 : (z 249 = true) := by
    simpa [unit305, unit247, unit191] using c985
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit248] using c981
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit250 : (z 250 = true) := by
    simpa [unit192, unit249, unit248] using c1037
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit308 : (z 308 = true) := by
    simpa [neg2, unit306, unit250] using c1093
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit307, unit249] using c1090
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit251, unit307, unit306] using c3192
  simpa [unit195, unit253, unit252, unit251] using c1187

theorem derive57_3498 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3497 : (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c3445 : (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c3446 : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c3134 : (z 283 = true) ∨ (z 281 = true) ∨ (z 284 = true) ∨ (z 339 = true) ∨ ¬ (z 230 = true) ∨ (z 286 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c2643 : (z 344 = true) ∨ (z 337 = true) ∨ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c987 : (z 191 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c3119 : (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 220 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2286 : (z 217 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2247 : (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 331 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1648 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 317 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    : ¬ (z 238 = true) ∨ (z 297 = true) ∨ ¬ (z 240 = true) ∨ (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit234 : (z 234 = true) := by
    simpa [neg3, neg4] using c3497
  have unit237 : (z 237 = true) := by
    simpa [neg3, unit234] using c3216
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg3, unit234] using c334
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg4] using c3450
  have unit345 : (z 345 = true) := by
    simpa [neg4] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg4, unit345] using c46
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit237, neg0] using c439
  have unit180 : (z 180 = true) := by
    simpa [unit236, unit237, neg0] using c436
  have unit296 : (z 296 = true) := by
    simpa [neg4, unit294, neg0] using c493
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg2] using c534
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg1, unit296] using c592
  have unit295 : (z 295 = true) := by
    simpa [unit344, neg1, unit239] using c543
  have unit299 : (z 299 = true) := by
    simpa [unit298, neg1] using c641
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c442
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c391
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit285 : (z 285 = true) := by
    simpa [unit236, unit290] using c3317
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit177 : (z 177 = true) := by
    simpa [unit234, neg3, unit289] using c3222
  have unit232 : (z 232 = true) := by
    simpa [unit234, unit289, unit233] using c3445
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit234, unit233, neg4] using c3446
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit176, unit177] using c226
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit237] using c431
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit286, unit285, unit230] using c34
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit176] using c175
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit230, unit174] using c79
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg1, unit183, unit239] using c588
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, neg2] using c581
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg2] using c634
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, unit342, unit341] using c2795
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit340, unit341] using c2742
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit281 : (z 281 = true) := by
    simpa [unit283, unit284, unit339, unit230, unit286] using c3134
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit337 : (z 337 = true) := by
    simpa [unit344, unit339, unit281] using c2643
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit345] using c3069
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg4, unit280, unit338] using c2596
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit336, unit222, unit280] using c2538
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg4, unit247, unit303] using c946
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit249 : (z 249 = true) := by
    simpa [unit191, unit248, unit247] using c987
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit223] using c3119
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit275 : (z 275 = true) := by
    simpa [unit333, unit277, unit219] using c2385
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit274 : (z 274 = true) := by
    simpa [unit218, unit275, unit276] using c2336
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit273 : (z 273 = true) := by
    simpa [unit217, unit274, unit275] using c2286
  have unit330 : (z 330 = true) := by
    simpa [neg4, unit332, unit274] using c2293
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit251, unit195] using c1185
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit273] using c2232
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit345, unit331] using c2247
  have unit311 : (z 311 = true) := by
    simpa [neg4, unit309, unit253] using c1243
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit344, unit254, unit310] using c1296
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit312, unit198, unit254] using c1338
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit270 : (z 270 = true) := by
    simpa [unit214, unit271, unit272] using c2136
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit312, unit311] using c1342
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit270] using c2082
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit258] using c1481
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit260 : (z 260 = true) := by
    simpa [unit202, unit259, unit258] using c1537
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit267] using c1932
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit318 : (z 318 = true) := by
    simpa [unit344, unit316, unit260] using c1593
  have unit265 : (z 265 = true) := by
    simpa [unit209, unit266, unit267] using c1886
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit345, unit317] using c1648
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg4, unit265, unit323] using c1846
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  simpa [unit321, unit207, unit263, unit265] using c1788

theorem derive57_3499 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3314 : (z 238 = true) ∨ (z 236 = true) ∨ (z 290 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c3055 : (z 178 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg2, neg1] using c334
  have unit290 : (z 290 = true) := by
    simpa [neg0, unit236] using c3314
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, neg0] using c435
  have unit179 : (z 179 = true) := by
    simpa [neg3, unit180] using c375
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg3, unit179] using c326
  have unit176 : (z 176 = true) := by
    simpa [unit177, neg3] using c275
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1, neg2, unit177] using c3222
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit177, neg2, neg1] using c287
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit176, unit233] using c3443
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c183
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c176
  simpa [neg3, unit177, unit180, unit236, unit232, unit175, unit174] using c3055

theorem derive57_3500 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3497 : (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c3498 : ¬ (z 238 = true) ∨ (z 297 = true) ∨ ¬ (z 240 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    : ¬ (z 240 = true) ∨ (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit234 : (z 234 = true) := by
    simpa [neg1, neg2] using c3497
  have unit237 : (z 237 = true) := by
    simpa [neg1, unit234] using c3216
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg1, unit234] using c334
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg2] using c3450
  have unit238 : (z 238 = true) := by
    simpa [unit234, neg1, unit178] using c3499
  have unit180 : (z 180 = true) := by
    simpa [unit236, unit237, unit238] using c436
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit237, unit238] using c439
  have unit345 : (z 345 = true) := by
    simpa [neg2] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit345] using c46
  have unit239 : (z 239 = true) := by
    simpa [unit238, neg0] using c534
  have unit297 : (z 297 = true) := by
    simpa [unit238, neg0, neg1, neg2] using c3498
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit344, unit239, unit297] using c546
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit295, unit237, unit239] using c488
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg1, unit291, unit293] using c344
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit181, unit180, unit237] using c432
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit233 : (z 233 = true) := by
    simpa [unit291, neg1, unit177] using c285
  have unit289 : (z 289 = true) := by
    simpa [unit344, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  simpa [neg2, unit232, unit288, unit290] using c196

theorem derive57_3501 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c3414 : (z 345 = true) ∨ (z 343 = true))
    (c46 : (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c3497 : (z 234 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c3500 : ¬ (z 240 = true) ∨ (z 235 = true) ∨ (z 343 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c378 : (z 122 = true) ∨ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 180 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c3417 : ¬ (z 280 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 227 = true) ∨ (z 283 = true) ∨ (z 338 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c3017 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c3006 : (z 183 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c3088 : ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c3402 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ (z 130 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2278 : (z 160 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2247 : (z 329 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 331 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2078 : (z 156 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1877 : (z 266 = true) ∨ (z 208 = true) ∨ (z 210 = true) ∨ ¬ (z 152 = true))
    (c1874 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 151 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    : (z 235 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg1] using c3450
  have unit345 : (z 345 = true) := by
    simpa [neg1] using c3414
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg1, unit345] using c46
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg1] using c3497
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, unit234] using c334
  have unit237 : (z 237 = true) := by
    simpa [neg0, unit234] using c3216
  have unit238 : (z 238 = true) := by
    simpa [unit234, neg0, unit178] using c3499
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit237, unit238] using c439
  have unit180 : (z 180 = true) := by
    simpa [unit236, unit237, unit238] using c436
  have unit296 : (z 296 = true) := by
    simpa [neg1, unit294, unit238] using c493
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, neg1] using c3500
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit296, unit238] using c540
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, unit238, unit237] using c490
  have unit181 : (z 181 = true) := by
    simpa [unit239, unit238, unit237] using c487
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit299 : (z 299 = true) := by
    simpa [neg1, unit297, unit241] using c643
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit237, unit181] using c431
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit238, unit180] using c482
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg0, unit291, unit293] using c344
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit122 : (z 122 = true) := by
    simpa [unit178, unit179, unit180] using c378
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit234, neg0, unit177] using c3222
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit177, neg0, unit234] using c287
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit176, unit233] using c3443
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c183
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg1, unit229, unit287] using c42
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit232, unit174, unit176] using c180
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c176
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg1, unit344, unit345] using c2864
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit119 : (z 119 = true) := by
    simpa [unit177, unit176, unit175] using c229
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg1, unit339, unit341] using c2743
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit176] using c223
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c268
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit282, unit227, unit283, unit338] using c3417
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit179] using c373
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, unit173] using c72
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit115, unit116] using c14
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit125, unit124, unit292, unit291, unit234, unit233, unit175, unit344] using c3017
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit128 : (z 128 = true) := by
    simpa [unit125, unit124, unit182] using c3003
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit284, unit170, unit228] using c2780
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit184, unit240, unit241] using c636
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, unit283, unit282] using c2687
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit223 : (z 223 = true) := by
    simpa [unit281, unit225, unit167] using c2627
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c684
  have unit186 : (z 186 = true) := by
    simpa [unit183, unit296, unit297, unit241, unit242, unit185, unit292, unit233, unit232, unit175, unit174, neg1, unit344] using c3006
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit222 : (z 222 = true) := by
    simpa [unit166, unit223, unit224] using c2578
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit187 : (z 187 = true) := by
    simpa [unit129, unit186, unit185] using c729
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit242] using c733
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit279, unit223] using c2531
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : (z 245 = true) := by
    simpa [unit301, unit243, unit187] using c785
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit189 : (z 189 = true) := by
    simpa [unit296, unit297, unit241, unit300, unit244, neg1, unit245, unit344] using c3088
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit278, unit222] using c2481
  have unit219 : (z 219 = true) := by
    simpa [unit163, unit220, unit221] using c2428
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit188] using c823
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit218 : (z 218 = true) := by
    simpa [unit162, unit219, unit220] using c2378
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit130] using c3402
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit345] using c3069
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, unit247, unit303] using c946
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit218] using c2324
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit331 : (z 331 = true) := by
    simpa [unit344, unit333, unit275] using c2343
  have unit216 : (z 216 = true) := by
    simpa [unit160, unit217, unit218] using c2278
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : (z 330 = true) := by
    simpa [neg1, unit332, unit274] using c2293
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit215] using c2174
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit345, unit331] using c2247
  have unit193 : (z 193 = true) := by
    simpa [unit135, unit192, unit191] using c1029
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit194 : (z 194 = true) := by
    simpa [unit136, unit193, unit192] using c1079
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit344, unit251, unit307] using c1146
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit212 : (z 212 = true) := by
    simpa [unit156, unit213, unit214] using c2078
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit196 : (z 196 = true) := by
    simpa [unit138, unit195, unit194] using c1179
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit212] using c2024
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit309, unit195, unit251] using c1188
  have unit197 : (z 197 = true) := by
    simpa [unit139, unit196, unit195] using c1229
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg1, unit268, unit326] using c1996
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit254, unit140, unit196] using c1280
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit208 : (z 208 = true) := by
    simpa [unit266, unit210, unit152] using c1877
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit209] using c1874
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg1, unit265, unit323] using c1846
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit266, unit208] using c1835
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c1818
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit321, unit207, unit265] using c1788
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c1767
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c1734
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c1683
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit263, unit149, unit207] using c1730
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit261] using c1584
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit204 : (z 204 = true) := by
    simpa [unit262, unit261, unit260] using c1637
  simpa [unit205, unit204, unit261, unit203] using c1632

theorem derive57_3502 (z : ℕ → Bool)
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c3501 : (z 235 = true) ∨ (z 343 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c3446 : ¬ (z 234 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true))
    : ¬ (z 234 = true) ∨ (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg2] using c3450
  have unit176 : (z 176 = true) := by
    simpa [neg1, unit178] using c275
  have unit235 : (z 235 = true) := by
    simpa [neg2] using c3501
  have unit233 : (z 233 = true) := by
    simpa [neg1, neg0, unit235] using c286
  simpa [neg0, unit176, unit233, neg2] using c3446

theorem derive57_3503 (z : ℕ → Bool)
    (c3501 : (z 235 = true) ∨ (z 343 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c3502 : ¬ (z 234 = true) ∨ (z 177 = true) ∨ (z 343 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    : (z 177 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit235 : (z 235 = true) := by
    simpa [neg1] using c3501
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg1] using c3450
  have unit176 : (z 176 = true) := by
    simpa [neg0, unit178] using c275
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg1] using c3502
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c284
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c233
  simpa [unit232, unit176, unit233] using c3443

theorem derive57_3504 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3501 : (z 235 = true) ∨ (z 343 = true))
    (c3503 : (z 177 = true) ∨ (z 343 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c3443 : ¬ (z 232 = true) ∨ ¬ (z 176 = true) ∨ (z 233 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    : ¬ (z 232 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit235 : (z 235 = true) := by
    simpa [neg1] using c3501
  have unit177 : (z 177 = true) := by
    simpa [neg1] using c3503
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, unit177, unit235] using c288
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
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
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit288, unit230, neg0] using c138
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, unit233] using c3443
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c175
  simpa [unit176, unit175, unit177] using c226

theorem derive57_3505 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3450 : ¬ (z 178 = true) ∨ (z 343 = true))
    (c3501 : (z 235 = true) ∨ (z 343 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c3503 : (z 177 = true) ∨ (z 343 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3504 : ¬ (z 232 = true) ∨ (z 343 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c3208 : ¬ (z 177 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 293 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c3215 : ¬ (z 237 = true) ∨ ¬ (z 177 = true) ∨ (z 181 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true))
    : (z 343 = true) := by
  by_contra negated
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit178 : ¬ (z 178 = true) := by
    simpa [negated] using c3450
  have unit235 : (z 235 = true) := by
    simpa [negated] using c3501
  have unit293 : (z 293 = true) := by
    simpa [negated, unit291, unit235] using c343
  have unit177 : (z 177 = true) := by
    simpa [negated] using c3503
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, unit177, unit235] using c288
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233] using c3227
  have unit232 : ¬ (z 232 = true) := by
    simpa [negated] using c3504
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c233
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, unit234] using c337
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit178, unit177, unit234] using c282
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit177, unit234, unit293, unit291, unit233, unit176] using c3208
  simpa [unit237, unit177, unit181, unit232, unit233, unit176, unit289] using c3215

theorem derive57_3506 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c3208 : ¬ (z 177 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 293 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c3217 : (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ (z 176 = true))
    (c3215 : ¬ (z 237 = true) ∨ ¬ (z 177 = true) ∨ (z 181 = true) ∨ (z 232 = true) ∨ (z 233 = true) ∨ (z 176 = true) ∨ (z 289 = true))
    : (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2] using c3227
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg2, neg3] using c234
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg1, neg3, unit293, unit291, neg2, neg0] using c3208
  have unit237 : (z 237 = true) := by
    simpa [neg3, neg2, neg0] using c3217
  simpa [unit237, neg1, unit181, unit232, neg2, neg0, unit289] using c3215

theorem derive57_3507 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3506 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c3409 : (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 120 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2527 : (z 279 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2287 : (z 217 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c3172 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ (z 275 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c2183 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2135 : (z 328 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2074 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 155 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2028 : (z 155 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1924 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 152 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1777 : (z 264 = true) ∨ (z 206 = true) ∨ (z 208 = true) ∨ ¬ (z 150 = true))
    (c1774 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 149 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1728 : (z 149 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    : ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3227
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit343, unit287] using c43
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg1, neg2] using c234
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg1] using c183
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit342, unit229] using c2839
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit235 : (z 235 = true) := by
    simpa [unit291, neg1, neg0] using c285
  have unit176 : (z 176 = true) := by
    simpa [neg0, neg1, neg2] using c3506
  have unit178 : (z 178 = true) := by
    simpa [neg0, neg2, unit176] using c282
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit232, unit174, unit176] using c180
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit176] using c176
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit292, unit178, neg2] using c338
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit235, neg0] using c332
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg1, unit175, neg0] using c230
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c217
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, neg0] using c273
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit173] using c22
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  have unit123 : (z 123 = true) := by
    simpa [unit121, unit120] using c3409
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit180 : (z 180 = true) := by
    simpa [unit122, unit179, unit178] using c379
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit237, unit123, unit179] using c430
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit180] using c423
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit284, unit228] using c2781
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, unit227, unit285] using c2788
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit181, unit237, unit238] using c486
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit225 : (z 225 = true) := by
    simpa [unit169, unit226, unit227] using c2728
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit184 : (z 184 = true) := by
    simpa [unit240, unit182, unit126] using c577
  have unit185 : (z 185 = true) := by
    simpa [unit127, unit184, unit183] using c629
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit282, unit168, unit226] using c2680
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit242 : (z 242 = true) := by
    simpa [unit298, unit240, unit184] using c635
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit242, unit184] using c682
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, unit282, unit281] using c2637
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit186] using c723
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c2533
  have unit221 : (z 221 = true) := by
    simpa [unit279, unit223, unit165] using c2527
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit301, unit187, unit243] using c788
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit278, unit222] using c2481
  have unit277 : (z 277 = true) := by
    simpa [unit335, unit279, unit221] using c2485
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit334, unit220, unit278] using c2438
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, unit302, unit303] using c894
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit189] using c873
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit162, unit220] using c2380
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, unit246, unit247] using c936
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit217, unit275, unit274] using c2287
  have unit215 : (z 215 = true) := by
    simpa [unit273, unit217, unit159] using c2227
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit216] using c2224
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit191, unit135] using c1027
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit275] using c3172
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c2168
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit158] using c2117
  have unit251 : (z 251 = true) := by
    simpa [unit307, unit249, unit193] using c1085
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c2183
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit270 : (z 270 = true) := by
    simpa [unit328, unit272, unit214] using c2135
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit213] using c2074
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit194, unit250] using c1138
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : (z 326 = true) := by
    simpa [unit345, unit328, unit270] using c2093
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c2018
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit155] using c1967
  have unit211 : (z 211 = true) := by
    simpa [unit155, unit212, unit213] using c2028
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit252, unit138, unit194] using c1180
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit344, unit269, unit327] using c2046
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit326, unit270] using c2039
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit268, unit212] using c1981
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit267, unit153, unit211] using c1930
  have unit312 : (z 312 = true) := by
    simpa [unit344, unit310, unit254] using c1293
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit154, unit153, unit210] using c1924
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, unit253, unit254] using c1286
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c1868
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit208, unit266, unit265] using c1837
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit197, unit141] using c1327
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, unit323] using c1842
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c1817
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit321, unit207, unit265] using c1788
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit322] using c1791
  have unit206 : (z 206 = true) := by
    simpa [unit264, unit208, unit150] using c1777
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit207] using c1774
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c1733
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit263, unit321, unit320] using c1745
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit205 : (z 205 = true) := by
    simpa [unit149, unit206, unit207] using c1728
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit262, unit206] using c1681
  simpa [unit318, unit204, unit260, unit262] using c1638

theorem derive57_3508 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c3313 : ¬ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3507 : ¬ (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c152 : (z 288 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 343 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c3499 : (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 178 = true))
    (c3055 : (z 178 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c378 : (z 122 = true) ∨ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 180 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c3017 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c3324 : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2480 : (z 278 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c3402 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ (z 130 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2078 : (z 156 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1877 : (z 266 = true) ∨ (z 208 = true) ∨ (z 210 = true) ∨ ¬ (z 152 = true))
    (c1874 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 151 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1329 : (z 141 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 176 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3227
  have unit290 : (z 290 = true) := by
    simpa [unit289, unit291] using c241
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg1, neg2] using c3507
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg1, neg2] using c286
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, neg2] using c334
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit344 : ¬ (z 344 = true) := by
    simpa [unit290, unit291] using c3084
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit288, unit344, unit343] using c152
  have unit237 : (z 237 = true) := by
    simpa [unit235, neg2] using c3216
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit343, unit287] using c43
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg1, neg2] using c234
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg1] using c183
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit342, unit229] using c2839
  have unit174 : (z 174 = true) := by
    simpa [unit232, unit231, unit230] using c137
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, neg0] using c276
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit232, unit174, neg0] using c180
  have unit175 : (z 175 = true) := by
    simpa [unit174, neg0] using c176
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit238 : (z 238 = true) := by
    simpa [neg2, unit235, unit178] using c3499
  have unit180 : (z 180 = true) := by
    simpa [unit178, unit177, unit236, unit232, unit175, unit174] using c3055
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit119 : (z 119 = true) := by
    simpa [unit177, neg0, unit175] using c229
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit237, unit179] using c432
  have unit122 : (z 122 = true) := by
    simpa [unit178, unit179, unit180] using c378
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit173] using c22
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, neg0] using c223
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit238, unit180] using c482
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, unit181, unit237] using c488
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c268
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, unit238] using c534
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit239] using c583
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit284, unit228] using c2781
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit341, unit227, unit285] using c2788
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit179] using c373
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, unit173] using c72
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit115, unit116] using c14
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit344, unit281, unit339] using c2646
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit125, unit124, unit292, unit291, neg2, neg1, unit175, unit344] using c3017
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit128 : (z 128 = true) := by
    simpa [unit125, unit124, unit182] using c3003
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit281, unit282, unit226] using c3324
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit225 : (z 225 = true) := by
    simpa [unit169, unit226, unit227] using c2728
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit184, unit240, unit241] using c636
  have unit224 : (z 224 = true) := by
    simpa [unit168, unit225, unit226] using c2678
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c684
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit184, unit128] using c677
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit222 : (z 222 = true) := by
    simpa [unit166, unit223, unit224] using c2578
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit187 : (z 187 = true) := by
    simpa [unit129, unit186, unit185] using c729
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit242] using c733
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit221 : (z 221 = true) := by
    simpa [unit165, unit222, unit223] using c2528
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit278, unit164, unit222] using c2480
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : (z 245 = true) := by
    simpa [unit301, unit243, unit187] using c785
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit188] using c823
  have unit303 : (z 303 = true) := by
    simpa [unit344, unit301, unit245] using c843
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit130] using c3402
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit217 : (z 217 = true) := by
    simpa [unit275, unit219, unit161] using c2327
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit218] using c2324
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit215] using c2174
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit212 : (z 212 = true) := by
    simpa [unit156, unit213, unit214] using c2078
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : (z 195 = true) := by
    simpa [unit251, unit193, unit137] using c1127
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit212] using c2024
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit196 : (z 196 = true) := by
    simpa [unit138, unit195, unit194] using c1179
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit208 : (z 208 = true) := by
    simpa [unit266, unit210, unit152] using c1877
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit209] using c1874
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit199 : (z 199 = true) := by
    simpa [unit141, unit198, unit197] using c1329
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit322, unit323] using c1842
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit266, unit208] using c1835
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit264, unit208] using c1781
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c1818
  have unit315 : (z 315 = true) := by
    simpa [unit344, unit313, unit257] using c1443
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit321, unit207, unit265] using c1788
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c1767
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c1734
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c1683
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit263, unit149, unit207] using c1730
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit261] using c1584
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit205, unit206] using c1676
  simpa [unit204, unit262, unit261, unit260] using c1637

theorem derive57_3509 (z : ℕ → Bool)
    (c3505 : (z 343 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c324 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 120 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c579 : (z 126 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c879 : (z 132 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2905 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 139 = true) ∨ (z 249 = true) ∨ (z 194 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2328 : (z 161 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1398 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 312 = true))
    (c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2078 : (z 156 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2028 : (z 155 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1530 : (z 259 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c1568 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1985 : (z 325 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1617 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c1625 : (z 204 = true) ∨ (z 203 = true) ∨ (z 205 = true))
    (c1673 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 149 = true))
    (c1677 : (z 262 = true) ∨ (z 204 = true) ∨ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c1729 : (z 149 = true) ∨ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    : ¬ (z 179 = true) ∨ ¬ (z 299 = true) ∨ (z 298 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 334 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 178 = true) ∨ (z 294 = true) ∨ (z 236 = true) ∨ (z 177 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit343 : (z 343 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3505
  have unit333 : (z 333 = true) := by
    simpa [neg5, neg6] using c2441
  have unit281 : (z 281 = true) := by
    simpa [neg8, neg9] using c2683
  have unit121 : (z 121 = true) := by
    simpa [neg18, neg15, neg0] using c328
  have unit180 : (z 180 = true) := by
    simpa [neg0, neg4] using c426
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg17, neg15, unit180] using c380
  have unit238 : (z 238 = true) := by
    simpa [neg16, neg17, unit180] using c435
  have unit182 : (z 182 = true) := by
    simpa [neg4, unit238, unit180] using c482
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit122, unit121, neg15] using c324
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg3, unit238] using c534
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c268
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit241 : (z 241 = true) := by
    simpa [unit240, neg3] using c583
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, neg13, neg14] using c174
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, neg4] using c473
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, neg13] using c118
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit183 : (z 183 = true) := by
    simpa [unit125, unit182, neg4] using c529
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  have unit184 : (z 184 = true) := by
    simpa [unit126, unit183, unit182] using c579
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit184] using c623
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit116, unit115, neg12] using c20
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit241, unit183] using c632
  have unit242 : (z 242 = true) := by
    simpa [neg2, unit240, unit184] using c635
  have unit186 : (z 186 = true) := by
    simpa [unit128, unit185, unit184] using c679
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit115] using c2818
  have unit300 : (z 300 = true) := by
    simpa [neg20, neg2, unit242] using c693
  have unit243 : (z 243 = true) := by
    simpa [unit242, neg1, unit241] using c690
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit187] using c773
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg19, unit243, neg1] using c746
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit301, unit187, unit243] using c788
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg9, unit169, neg11] using c2730
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, neg10] using c2724
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit190 : (z 190 = true) := by
    simpa [unit132, unit189, unit188] using c879
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, neg10] using c2676
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, unit302, unit303] using c894
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit248 : (z 248 = true) := by
    simpa [unit304, unit246, unit190] using c935
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit190] using c923
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, neg8, unit281] using c2637
  have unit222 : (z 222 = true) := by
    simpa [unit280, unit224, unit166] using c2577
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit306 : (z 306 = true) := by
    simpa [neg20, unit304, unit248] using c993
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit278 : (z 278 = true) := by
    simpa [neg7, unit280] using c2533
  have unit221 : (z 221 = true) := by
    simpa [unit165, unit222, unit223] using c2528
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit135, unit192, unit191] using c1029
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit278, unit222] using c2481
  have unit277 : (z 277 = true) := by
    simpa [neg6, neg7, unit221] using c2485
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit220] using c2424
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit193] using c1073
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg5, unit220, unit278] using c2438
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit218 : (z 218 = true) := by
    simpa [unit162, unit219, unit220] using c2378
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit139 : (z 139 = true) := by
    simpa [unit191, unit193, unit249, unit194] using c2905
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg5, unit333] using c2395
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit217 : (z 217 = true) := by
    simpa [unit161, unit218, unit219] using c2328
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit197 : (z 197 = true) := by
    simpa [unit253, unit195, unit139] using c1227
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit196] using c1223
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit160, unit217] using c2274
  have unit312 : (z 312 = true) := by
    simpa [neg20, unit310, unit254] using c1293
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit329 : (z 329 = true) := by
    simpa [neg19, unit331, unit273] using c2243
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit254] using c1340
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit255, unit197] using c1332
  have unit313 : (z 313 = true) := by
    simpa [neg19, unit311, unit255] using c1343
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg20, unit272, unit330] using c2196
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit256, unit198] using c1382
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit343, unit312] using c1398
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, unit199] using c1373
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, unit214] using c2124
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg20, unit257, unit313] using c1446
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142] using c1418
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit212 : (z 212 = true) := by
    simpa [unit156, unit213, unit214] using c2078
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit315, unit201, unit257] using c1488
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit211 : (z 211 = true) := by
    simpa [unit155, unit212, unit213] using c2028
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit259, unit145, unit201] using c1530
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit144, unit145, unit202] using c1523
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit146, unit145] using c1568
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit267 : (z 267 = true) := by
    simpa [unit325, unit269, unit211] using c1985
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit268, unit212] using c1981
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit155, unit154, unit211] using c1974
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c1583
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c1576
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit146] using c1617
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit324, unit210, unit268] using c1938
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit267, unit211] using c1931
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit154] using c1918
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit204, unit260, unit261] using c1636
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit203] using c1625
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit147, unit148, unit205] using c1673
  have unit206 : (z 206 = true) := by
    simpa [unit262, unit204, unit148] using c1677
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c1867
  have unit207 : (z 207 = true) := by
    simpa [unit149, unit206, unit205] using c1729
  simpa [unit265, unit151, unit207, unit209] using c1830

theorem derive57_3510 (z : ℕ → Bool)
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c2914 : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit183 : (z 183 = true) := by
    simpa [neg5, neg2, neg0] using c586
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg0, neg1, neg2, neg5, neg6, neg4] using c2914
  have unit182 : (z 182 = true) := by
    simpa [neg6, unit183] using c526
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg5, neg6, unit183] using c530
  have unit123 : (z 123 = true) := by
    simpa [unit122, neg3] using c367
  have unit124 : (z 124 = true) := by
    simpa [neg4, neg6, unit182] using c478
  simpa [unit125, unit124, neg6, unit123] using c474

theorem derive57_3511 (z : ℕ → Bool)
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c3052 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c3426 : ¬ (z 120 = true) ∨ (z 131 = true) ∨ (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) ∨ (z 121 = true) ∨ ¬ (z 124 = true) ∨ (z 176 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c821 : (z 74 = true) ∨ (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 130 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2519 : (z 222 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2470 : (z 107 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true))
    (c1169 : (z 195 = true) ∨ (z 137 = true) ∨ (z 139 = true) ∨ ¬ (z 81 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c2320 : (z 104 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c1221 : (z 82 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c2270 : (z 103 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1271 : (z 83 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1277 : (z 254 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 140 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true))
    (c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1371 : (z 85 = true) ∨ (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 141 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1970 : (z 97 = true) ∨ (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c1916 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 95 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1927 : (z 267 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 153 = true))
    (c1860 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c1809 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1772 : (z 207 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 182 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ ¬ (z 174 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg9, neg4] using c576
  have unit185 : (z 185 = true) := by
    simpa [unit184, neg9] using c625
  have unit126 : (z 126 = true) := by
    simpa [neg2, neg4, neg3] using c524
  have unit305 : (z 305 = true) := by
    simpa [neg5, neg6] using c941
  have unit281 : (z 281 = true) := by
    simpa [neg17, neg18] using c2683
  have unit172 : (z 172 = true) := by
    simpa [neg22, neg21] using c22
  have unit118 : (z 118 = true) := by
    simpa [neg24, neg23, neg25] using c179
  have unit120 : (z 120 = true) := by
    simpa [neg11, neg0] using c317
  have unit66 : (z 66 = true) := by
    simpa [neg0, neg1, neg3] using c420
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg24, unit118, unit120] using c222
  have unit63 : (z 63 = true) := by
    simpa [neg11, unit120, unit119] using c271
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg23, unit119] using c173
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit120] using c265
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg25, unit118] using c123
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, neg1] using c415
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg21, unit117] using c71
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg22, unit115] using c2823
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg20, unit171] using c2773
  have unit168 : (z 168 = true) := by
    simpa [unit169, neg19, unit170] using c2723
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit59] using c5
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg9, unit69, neg2] using c572
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg18, unit169, neg20] using c2730
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg17, unit168, neg19] using c2680
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, unit114, unit171] using c2816
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, neg4, neg12, neg9, neg13] using c3052
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, neg17, unit281] using c2637
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, unit114] using c2760
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit128, unit184, unit185] using c678
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit130 : (z 130 = true) := by
    simpa [unit186, unit128, unit72] using c719
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit278 : (z 278 = true) := by
    simpa [neg16, unit280] using c2533
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, neg10, neg8] using c736
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit131 : (z 131 = true) := by
    simpa [unit120, unit128, unit186, unit126, neg1, neg2, neg9, unit119, unit118, neg11, neg3, neg24] using c3426
  have unit188 : (z 188 = true) := by
    simpa [unit244, unit186, unit130] using c777
  have unit132 : (z 132 = true) := by
    simpa [unit74, unit131, unit130] using c821
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit225, unit111, unit169] using c2672
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit246 : (z 246 = true) := by
    simpa [neg7, unit244] using c833
  have unit189 : (z 189 = true) := by
    simpa [neg7, unit187, unit131] using c827
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit246, unit186, neg5, neg7] using c2942
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit247 : (z 247 = true) := by
    simpa [neg6, neg7, unit189] using c885
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit77, unit78, unit135] using c1015
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, unit224, unit223] using c2579
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg16, unit165, unit223] using c2530
  have unit164 : (z 164 = true) := by
    simpa [unit222, unit166, unit108] using c2519
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit165] using c2516
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c2460
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, neg5, unit305] using c994
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit79, unit78] using c1060
  have unit81 : (z 81 = true) := by
    simpa [unit80, unit79] using c1109
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg16, unit278] using c2487
  have unit163 : (z 163 = true) := by
    simpa [unit107, unit164, unit165] using c2470
  have unit162 : (z 162 = true) := by
    simpa [unit106, unit163, unit164] using c2420
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit137, unit193, unit194] using c1128
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg15, unit220, unit278] using c2438
  have unit219 : (z 219 = true) := by
    simpa [unit277, unit221, unit163] using c2427
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit162, unit220] using c2380
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit162] using c2366
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit252, unit138, unit194] using c1180
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit80, unit81, unit138] using c1165
  have unit139 : (z 139 = true) := by
    simpa [unit195, unit137, unit81] using c1169
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg15, neg14] using c2395
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit160 : (z 160 = true) := by
    simpa [unit104, unit161, unit162] using c2320
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit82, unit81] using c1210
  have unit140 : (z 140 = true) := by
    simpa [unit82, unit139, unit138] using c1221
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, neg14] using c2342
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit159 : (z 159 = true) := by
    simpa [unit103, unit160, unit161] using c2270
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit141 : (z 141 = true) := by
    simpa [unit83, unit140, unit139] using c1271
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1259
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit196, unit140] using c1277
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg27, unit272, unit330] using c2196
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit215 : (z 215 = true) := by
    simpa [unit273, unit217, unit159] using c2227
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit306, unit251, unit254, unit305] using c2919
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit255, unit141, unit197] using c1330
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit198, unit140] using c1324
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit141] using c1315
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit85, unit84] using c1360
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit254, unit198] using c1335
  have unit271 : (z 271 = true) := by
    simpa [unit329, unit273, unit215] using c2185
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit199, unit255, unit256] using c1386
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit143 : (z 143 = true) := by
    simpa [unit85, unit142, unit141] using c1371
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit200, unit144] using c1477
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit154 : (z 154 = true) := by
    simpa [unit98, unit155, unit156] using c2020
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit153 : (z 153 = true) := by
    simpa [unit97, unit154, unit155] using c1970
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit153] using c1916
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg26, unit261, unit317] using c1646
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit211, unit153] using c1927
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c1860
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c1809
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit210, unit154] using c1923
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit209, unit153] using c1873
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit263, unit149, unit205] using c1730
  simpa [unit207, unit93, unit149, unit151] using c1772

theorem derive57_3512 (z : ℕ → Bool)
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c3511 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 182 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ ¬ (z 174 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c2916 : ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) ∨ ¬ (z 63 = true))
    (c3427 : ¬ (z 122 = true) ∨ (z 128 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true) ∨ (z 121 = true) ∨ ¬ (z 124 = true) ∨ (z 180 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c3052 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c3272 : ¬ (z 193 = true) ∨ ¬ (z 133 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true) ∨ (z 190 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c3051 : (z 251 = true) ∨ ¬ (z 313 = true) ∨ (z 249 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1071 : (z 79 = true) ∨ (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 135 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3049 : (z 249 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ (z 304 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2469 : (z 221 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1335 : (z 312 = true) ∨ (z 254 = true) ∨ (z 256 = true) ∨ ¬ (z 198 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c3366 : ¬ (z 218 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 280 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c1269 : (z 197 = true) ∨ (z 139 = true) ∨ (z 141 = true) ∨ ¬ (z 83 = true))
    (c1321 : (z 84 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true))
    (c2169 : (z 215 = true) ∨ (z 157 = true) ∨ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2016 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2077 : (z 270 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 156 = true))
    (c1538 : (z 316 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c1970 : (z 97 = true) ∨ (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1580 : (z 260 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1920 : (z 96 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 154 = true))
    (c1872 : (z 209 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 182 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 300 = true) ∨ (z 242 = true) ∨ (z 121 = true) ∨ (z 180 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 333 = true) ∨ (z 334 = true) ∨ (z 279 = true) ∨ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 175 = true) ∨ (z 176 = true) ∨ ¬ (z 174 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit305 : (z 305 = true) := by
    simpa [neg1, neg2] using c941
  have unit281 : (z 281 = true) := by
    simpa [neg15, neg16] using c2683
  have unit172 : (z 172 = true) := by
    simpa [neg20, neg19] using c22
  have unit118 : (z 118 = true) := by
    simpa [neg22, neg21, neg23] using c179
  have unit124 : (z 124 = true) := by
    simpa [neg9, neg11, neg0] using c478
  have unit125 : (z 125 = true) := by
    simpa [neg5, neg0, neg11] using c529
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg5, neg0] using c576
  have unit123 : (z 123 = true) := by
    simpa [unit124, neg11, unit125] using c473
  have unit126 : (z 126 = true) := by
    simpa [unit125, neg0, unit124] using c524
  have unit185 : (z 185 = true) := by
    simpa [unit184, neg5] using c625
  have unit122 : (z 122 = true) := by
    simpa [unit123, unit125, unit124, neg0, neg1, neg2, neg3, neg4, neg5, neg7, neg8, neg9, neg10, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25] using c3511
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg8, unit122] using c318
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg0, neg5, neg11, neg9, unit122, neg8] using c2916
  have unit128 : (z 128 = true) := by
    simpa [unit122, unit126, unit123, unit125, neg8, unit124, neg9] using c3427
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg8] using c267
  have unit127 : (z 127 = true) := by
    simpa [unit128, neg0, neg9, neg5, neg10] using c3052
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit184, unit126, unit128] using c622
  have unit186 : (z 186 = true) := by
    simpa [neg7, unit184, unit128] using c677
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, unit127] using c674
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg21, unit119] using c173
  have unit62 : (z 62 = true) := by
    simpa [unit120, unit119, unit118] using c221
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg5, unit125, unit127] using c572
  have unit187 : (z 187 = true) := by
    simpa [unit186, neg4, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [neg6, neg7, unit186] using c735
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit186, unit128] using c724
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg23, unit118] using c123
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, unit119] using c216
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c609
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg3, unit244] using c834
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg19, unit117] using c71
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit172, unit116] using c19
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit128] using c665
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg3, unit131, unit187] using c830
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit247 : (z 247 = true) := by
    simpa [unit246, neg3] using c883
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg20, unit115] using c2823
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, unit246, unit247] using c936
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg18, unit171] using c2773
  have unit168 : (z 168 = true) := by
    simpa [unit169, neg17, unit170] using c2723
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, unit116] using c64
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, neg1, unit305] using c994
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg16, unit169, neg18] using c2730
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg15, unit168, neg17] using c2680
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit224, neg15, unit281] using c2637
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit278 : (z 278 = true) := by
    simpa [neg14, unit280] using c2533
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, unit170] using c2766
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit133, unit249, unit191, unit190] using c3272
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit192 : (z 192 = true) := by
    simpa [unit248, unit190, unit134] using c977
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit167 : (z 167 = true) := by
    simpa [unit111, unit168, unit169] using c2670
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit224, unit110, unit168] using c2622
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit192, unit134] using c1024
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit249, unit306, unit307, unit186, unit189, unit248, neg3] using c3051
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit166, unit224, unit223] using c2579
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit137 : (z 137 = true) := by
    simpa [unit79, unit136, unit135] using c1071
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit249, unit252, unit251, neg1, unit307, unit186, unit189, unit248, neg3] using c3049
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit164] using c2466
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit194, unit80, unit136] using c1122
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit137] using c1115
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c2410
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c2359
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg14, unit278] using c2487
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit165, unit107] using c2469
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg13, unit220, unit278] using c2438
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit254, unit198] using c1335
  have unit219 : (z 219 = true) := by
    simpa [unit277, unit221, unit163] using c2427
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit220, unit164] using c2423
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, neg13, neg12] using c2395
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit276, unit222, unit223, unit225, unit280] using c3366
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, neg12] using c2342
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, unit276, unit275] using c2337
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit218, unit104, unit162] using c2322
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit139, unit83] using c1269
  have unit142 : (z 142 = true) := by
    simpa [unit84, unit141, unit140] using c1321
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit161] using c2316
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit197, unit141] using c1327
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit159, unit217, unit216] using c2229
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit103, unit104] using c2260
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit103] using c2209
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg25, unit272, unit330] using c2196
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit256, unit198] using c1382
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit145 : (z 145 = true) := by
    simpa [unit87, unit144, unit143] using c1471
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit87, unit86] using c1460
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit158] using c2166
  have unit157 : (z 157 = true) := by
    simpa [unit215, unit159, unit101] using c2169
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit315 : (z 315 = true) := by
    simpa [neg25, unit313, unit257] using c1443
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2110
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2059
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit316 : ¬ (z 316 = true) := by
    simpa [neg24, unit258, unit314] using c1496
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit155] using c2016
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c1960
  have unit212 : (z 212 = true) := by
    simpa [unit270, unit214, unit156] using c2077
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit316, unit202, unit258] using c1538
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit212, unit156] using c2023
  have unit153 : (z 153 = true) := by
    simpa [unit97, unit154, unit155] using c1970
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c1909
  have unit268 : (z 268 = true) := by
    simpa [unit326, unit270, unit212] using c2035
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit260, unit146, unit202] using c1580
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit203] using c1626
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit268, unit212] using c1981
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit267, unit153, unit211] using c1930
  have unit152 : (z 152 = true) := by
    simpa [unit96, unit153, unit154] using c1920
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit209, unit95, unit153] using c1872
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit204] using c1675
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c1818
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  simpa [unit150, unit208, unit207, unit206] using c1779

theorem derive57_3514 (z : ℕ → Bool)
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2515 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 109 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    : ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 165 = true) ∨ (z 166 = true) ∨ ¬ (z 110 = true) ∨ (z 280 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit164 : (z 164 = true) := by
    simpa [neg7, neg0, neg8, neg2, neg6] using c2890
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg1, neg0, neg3] using c2472
  have unit108 : (z 108 = true) := by
    simpa [neg4, neg3, unit164] using c2521
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, neg3] using c2515
  simpa [unit109, unit108, neg5] using c2560
