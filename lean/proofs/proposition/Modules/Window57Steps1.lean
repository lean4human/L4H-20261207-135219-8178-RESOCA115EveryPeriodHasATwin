import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_2859 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c44 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 342 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    : ¬ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0] using c2858
  have unit287 : (z 287 = true) := by
    simpa [neg0, neg2, neg1] using c44
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, neg4, unit287] using c148
  simpa [unit288, unit287, neg3, neg0] using c96

theorem derive57_2860 (z : ℕ → Bool)
    (c2859 : ¬ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 345 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c89 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 342 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c2859
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, neg0] using c38
  have unit289 : (z 289 = true) := by
    simpa [unit286] using c2857
  have unit288 : (z 288 = true) := by
    simpa [unit287, unit286] using c89
  simpa [unit287, unit288, neg2, unit289] using c147

theorem derive57_2861 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c142 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0] using c2858
  have unit287 : (z 287 = true) := by
    simpa [unit286, neg1] using c37
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit286, unit287, neg2] using c95
  simpa [unit288, unit287, neg0] using c142

theorem derive57_2862 (z : ℕ → Bool)
    (c2860 : ¬ (z 342 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 344 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c43 : (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 287 = true))
    (c90 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : ¬ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg0, neg2, neg1] using c2860
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit342, neg1] using c2861
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit342, unit286, neg0] using c43
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit287, unit286] using c90
  simpa [unit288, unit287, unit289] using c141

theorem derive57_2864 (z : ℕ → Bool)
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2697 : (z 338 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 340 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2788 : (z 341 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2739 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 284 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c137 : (z 174 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c2446 : (z 343 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c448 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 293 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c537 : (z 182 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c640 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 240 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1982 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1048 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 305 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1832 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 207 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1786 : (z 207 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1739 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 264 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1689 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 263 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1636 : (z 204 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit286 : (z 286 = true) := by
    simpa [neg2] using c2857
  have unit287 : (z 287 = true) := by
    simpa [neg1, neg2] using c141
  have unit229 : (z 229 = true) := by
    simpa [neg3, unit286, unit287] using c40
  have unit230 : (z 230 = true) := by
    simpa [neg1, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit287, unit229] using c88
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit290 : (z 290 = true) := by
    simpa [neg2, neg1] using c191
  have unit341 : ¬ (z 341 = true) := by
    simpa [neg3, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, neg3] using c2791
  have unit338 : (z 338 = true) := by
    simpa [neg0, neg6, unit340] using c2697
  have unit283 : (z 283 = true) := by
    simpa [unit341, unit340, neg0] using c2745
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit285] using c2784
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit341, unit283, unit285] using c2788
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg3, unit284, unit229] using c2838
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit340, unit284] using c2739
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit227] using c2825
  have unit281 : (z 281 = true) := by
    simpa [unit282, neg0, unit283] using c2689
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit228, unit172, unit229] using c27
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit337 : ¬ (z 337 = true) := by
    simpa [neg5, unit281, neg0] using c2646
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c74
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg4, unit280, unit338] using c2596
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c125
  have unit232 : (z 232 = true) := by
    simpa [unit174, unit231, unit230] using c137
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit174, unit175, unit232] using c181
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg2, unit175, unit231] using c188
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, unit232] using c234
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c226
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c275
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit233, neg2, unit290] using c244
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, unit336, unit335] using c2495
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [neg4, unit291, unit235] using c343
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit235] using c331
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg4, unit277, unit335] using c2446
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit236 : (z 236 = true) := by
    simpa [unit292, unit234, unit178] using c335
  have unit294 : (z 294 = true) := by
    simpa [neg5, unit292, unit236] using c393
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit294, unit236] using c440
  have unit295 : (z 295 = true) := by
    simpa [unit294, neg6, unit293] using c448
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit331 : (z 331 = true) := by
    simpa [neg5, unit333, unit275] using c2343
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit295, unit237] using c490
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg4, unit238, unit294] using c496
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit238] using c481
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg4, unit274, unit332] using c2296
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit218, unit217, unit274] using c2282
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg5, unit239, unit295] using c546
  have unit240 : (z 240 = true) := by
    simpa [unit182, unit239, unit238] using c537
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit241 : (z 241 = true) := by
    simpa [unit183, unit240, unit239] using c587
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c2175
  have unit271 : (z 271 = true) := by
    simpa [unit215, unit272, unit273] using c2186
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit298, unit240] using c640
  have unit299 : (z 299 = true) := by
    simpa [neg4, unit297, unit241] using c643
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit327 : (z 327 = true) := by
    simpa [neg4, unit329, unit271] using c2143
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit271] using c2132
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, unit241] using c690
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg5, unit242, unit298] using c696
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit326 : (z 326 = true) := by
    simpa [unit327, neg6, unit328] using c2097
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit244 : (z 244 = true) := by
    simpa [unit186, unit243, unit242] using c737
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit302 : (z 302 = true) := by
    simpa [neg4, unit300, unit244] using c793
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit326, unit270] using c2039
  have unit325 : ¬ (z 325 = true) := by
    simpa [neg5, unit269, unit327] using c2046
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit301, unit187, unit243] using c788
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg4, unit268, unit326] using c1996
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit268] using c1982
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit248 : (z 248 = true) := by
    simpa [unit304, unit246, unit190] using c935
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit306 : (z 306 = true) := by
    simpa [neg5, unit304, unit248] using c993
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit266, unit324, unit323] using c1895
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, unit247] using c931
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit307 : (z 307 = true) := by
    simpa [unit306, neg6, unit305] using c1048
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg4, unit265, unit323] using c1846
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit209, unit208, unit265] using c1832
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit266, unit208] using c1835
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c976
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit307, unit249] using c1090
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg4, unit250, unit306] using c1096
  have unit320 : (z 320 = true) := by
    simpa [unit321, unit322] using c1791
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c1776
  have unit263 : (z 263 = true) := by
    simpa [unit207, unit264, unit265] using c1786
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit251, unit307] using c1146
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit207] using c1725
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit320, unit264] using c1739
  have unit319 : (z 319 = true) := by
    simpa [neg5, unit321, unit263] using c1743
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit319, unit263] using c1689
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg4, unit262, unit320] using c1696
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit206, unit205, unit262] using c1682
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit252 : (z 252 = true) := by
    simpa [unit194, unit251, unit250] using c1137
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit205] using c1626
  have unit260 : (z 260 = true) := by
    simpa [unit204, unit261, unit262] using c1636
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit253 : (z 253 = true) := by
    simpa [unit195, unit252, unit251] using c1187
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit259 : (z 259 = true) := by
    simpa [unit203, unit260, unit261] using c1586
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit311 : (z 311 = true) := by
    simpa [neg4, unit309, unit253] using c1243
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit316, unit260] using c1539
  have unit315 : (z 315 = true) := by
    simpa [neg4, unit317, unit259] using c1543
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg5, unit254, unit310] using c1296
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit315, unit259] using c1489
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit312, unit311] using c1342
  simpa [unit313, unit199, unit255, unit257] using c1388

theorem derive57_2866 (z : ℕ → Bool)
    (c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    : ¬ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 333 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit216 : (z 216 = true) := by
    simpa [neg3, neg0, neg1] using c2237
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg3, neg0] using c2284
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg4, neg2, neg0] using c2188
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg6, unit275, neg5] using c2385
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, neg0] using c2231
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit217, unit216] using c2276
  simpa [unit218, unit217, unit219] using c2325

theorem derive57_2867 (z : ℕ → Bool)
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    : ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true) ∨ (z 266 = true) ∨ (z 321 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit270 : (z 270 = true) := by
    simpa [neg7, neg9] using c2084
  have unit213 : (z 213 = true) := by
    simpa [neg0, neg9, neg5] using c2131
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, neg0] using c2081
  have unit211 : (z 211 = true) := by
    simpa [unit212, neg7, unit213] using c2031
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg6, unit212] using c1981
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg8, unit211, neg7] using c1988
  have unit265 : (z 265 = true) := by
    simpa [neg3, unit267] using c1883
  have unit208 : (z 208 = true) := by
    simpa [neg3, unit265, neg1] using c1837
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg4, neg2, unit265] using c1788
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit207, unit208, unit265] using c1831
  simpa [unit209, unit208, unit210] using c1876

theorem derive57_2868 (z : ℕ → Bool)
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1936 : (z 210 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, neg2] using c2126
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg0] using c2075
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit213, unit212, neg4] using c2032
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit267 : (z 267 = true) := by
    simpa [unit211, neg3, neg4] using c1986
  simpa [unit210, neg1, unit267, neg3] using c1936

theorem derive57_2869 (z : ℕ → Bool)
    (c2867 : ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true) ∨ (z 266 = true) ∨ (z 321 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 271 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    : ¬ (z 214 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 271 = true) ∨ (z 266 = true) ∨ (z 321 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 325 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg2] using c2867
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg1] using c1784
  simpa [unit265, unit264, neg3] using c1833

theorem derive57_2870 (z : ℕ → Bool)
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    : ¬ (z 209 = true) ∨ (z 208 = true) ∨ (z 267 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 215 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 339 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit153 : ¬ (z 153 = true) := by
    simpa [neg2, neg0, neg4] using c1930
  have unit152 : (z 152 = true) := by
    simpa [neg1, neg0, neg3] using c1878
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit153, unit152] using c1918
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit153] using c1967
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, neg5] using c2023
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c2068
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c2117
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, neg8] using c2173
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c2218
  have unit217 : (z 217 = true) := by
    simpa [unit159, neg6, neg8] using c2229
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit159] using c2267
  have unit218 : (z 218 = true) := by
    simpa [unit160, unit217, neg6] using c2279
  have unit219 : (z 219 = true) := by
    simpa [unit218, neg7, unit217] using c2332
  have unit276 : (z 276 = true) := by
    simpa [neg11, neg9, unit218] using c2335
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit276, unit218] using c2382
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit218] using c2323
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg10, unit276] using c2434
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c2368
  have unit279 : (z 279 = true) := by
    simpa [unit278, neg10] using c2483
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg13, unit278, neg12] using c2535
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c2417
  have unit221 : (z 221 = true) := by
    simpa [unit163, unit220, unit219] using c2429
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg12, unit279] using c2584
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c2526
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit221] using c2473
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg15, unit281, neg14] using c2685
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c2518
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit281, unit223, unit225] using c2627
  simpa [unit166, unit165, unit167] using c2567

theorem derive57_2871 (z : ℕ → Bool)
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    : ¬ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit275 : (z 275 = true) := by
    simpa [neg7, neg6] using c2283
  have unit217 : (z 217 = true) := by
    simpa [neg0, unit275, neg1] using c2331
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg7, neg4, neg0] using c2280
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg6, neg5, unit217] using c2230
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, neg5] using c2174
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, neg3] using c2024
  simpa [unit154, neg2, unit155] using c1968

theorem derive57_2872 (z : ℕ → Bool)
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2523 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2579 : (z 166 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    : (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 276 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 339 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit278 : (z 278 = true) := by
    simpa [neg5, neg2] using c2433
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg0, neg1] using c2268
  have unit162 : (z 162 = true) := by
    simpa [unit161, neg0] using c2317
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, neg4] using c2373
  have unit220 : (z 220 = true) := by
    simpa [neg2, neg3, unit162] using c2377
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c2418
  have unit221 : (z 221 = true) := by
    simpa [unit163, unit220, neg4] using c2429
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c2467
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit278, unit220] using c2482
  have unit279 : (z 279 = true) := by
    simpa [neg7, neg5, unit221] using c2485
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit222] using c2523
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit279, unit221] using c2532
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg6, unit279] using c2584
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c2568
  have unit224 : (z 224 = true) := by
    simpa [unit166, unit223, unit222] using c2579
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg9, unit281, neg8] using c2685
  simpa [unit167, unit225, unit224, unit223] using c2629

theorem derive57_2873 (z : ℕ → Bool)
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2481 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 222 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 278 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit222 : (z 222 = true) := by
    simpa [neg6, neg0, neg2] using c2537
  have unit221 : (z 221 = true) := by
    simpa [neg5, neg2, neg0] using c2486
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg2, unit222] using c2481
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg5, neg4, unit221] using c2430
  have unit162 : (z 162 = true) := by
    simpa [neg3, neg4, unit220] using c2378
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, neg4] using c2374
  simpa [unit161, neg1, unit162] using c2318

theorem derive57_2874 (z : ℕ → Bool)
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2272 : (z 217 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2321 : (z 104 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c2315 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 105 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true))
    (c2469 : (z 221 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2527 : (z 279 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    : (z 163 = true) ∨ (z 162 = true) ∨ ¬ (z 222 = true) ∨ (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 217 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit281 : (z 281 = true) := by
    simpa [neg8, neg4] using c2583
  have unit164 : (z 164 = true) := by
    simpa [neg0, neg1] using c2417
  have unit161 : (z 161 = true) := by
    simpa [neg1, neg0] using c2367
  have unit103 : ¬ (z 103 = true) := by
    simpa [neg7, neg6, unit161] using c2272
  have unit104 : (z 104 = true) := by
    simpa [neg1, unit161, neg5] using c2321
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit103, unit104, unit161] using c2315
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit105, unit104] using c2360
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit105] using c2409
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit106, unit107, unit164] using c2465
  have unit165 : (z 165 = true) := by
    simpa [neg3, neg0, unit107] using c2469
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, unit107] using c2510
  have unit166 : (z 166 = true) := by
    simpa [unit108, unit165, unit164] using c2521
  have unit223 : (z 223 = true) := by
    simpa [neg4, neg3, unit165] using c2527
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c2559
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit223, unit165] using c2574
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg8, unit166, neg2] using c2580
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit224, unit110, unit166] using c2622
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c2626
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c2675
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit224, neg8, unit281] using c2636
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit168, unit167] using c2668
  have unit284 : (z 284 = true) := by
    simpa [neg9, unit282] using c2733
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit169, unit225, unit226] using c2728
  simpa [unit227, neg9, unit284, neg10] using c2786

theorem derive57_2875 (z : ℕ → Bool)
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg0, neg3, neg1] using c2687
  have unit284 : (z 284 = true) := by
    simpa [neg3, unit282] using c2733
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg4, neg2, unit282] using c2635
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg7, unit284, neg6] using c2838
  have unit227 : (z 227 = true) := by
    simpa [neg3, unit284, neg5] using c2786
  have unit226 : (z 226 = true) := by
    simpa [neg0, unit224] using c2675
  simpa [unit228, unit227, unit284, unit226] using c2782

theorem derive57_2876 (z : ℕ → Bool)
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2786 : (z 227 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg5, neg0, neg4] using c2838
  have unit227 : (z 227 = true) := by
    simpa [neg2, neg0, neg3] using c2786
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, neg0] using c2782
  simpa [unit226, neg1, unit227] using c2726

theorem derive57_2877 (z : ℕ → Bool)
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2874 : (z 163 = true) ∨ (z 162 = true) ∨ ¬ (z 222 = true) ∨ (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 217 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    : ¬ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 276 = true) ∨ (z 217 = true) ∨ (z 218 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg3, neg0] using c2476
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg7, neg9, unit220] using c2377
  have unit163 : (z 163 = true) := by
    simpa [unit162, neg0, neg3, neg4, neg5, neg6, neg8, neg10, neg11, neg12] using c2874
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg10, neg0, neg2] using c2580
  have unit165 : (z 165 = true) := by
    simpa [neg3, neg0, neg1] using c2528
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, neg0] using c2524
  simpa [unit164, unit163, unit165] using c2468

theorem derive57_2878 (z : ℕ → Bool)
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2871 : ¬ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2872 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 276 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 339 = true))
    (c2873 : ¬ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 278 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) ∨ (z 280 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2875 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2876 : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2877 : ¬ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 276 = true) ∨ (z 217 = true) ∨ (z 218 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    : ¬ (z 219 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit275 : (z 275 = true) := by
    simpa [neg6, neg5] using c2283
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c2871
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, neg0] using c2326
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit218, neg6, unit275] using c2336
  have unit159 : (z 159 = true) := by
    simpa [unit217, neg3, neg4] using c2229
  have unit278 : (z 278 = true) := by
    simpa [neg7, unit276] using c2433
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit276, unit218, neg0, neg7, neg8, neg9, neg10, neg12] using c2872
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit160, unit278, unit218, neg0, neg7, neg8] using c2873
  have unit281 : (z 281 = true) := by
    simpa [neg8, unit279] using c2583
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg9, neg7, unit279] using c2485
  have unit225 : (z 225 = true) := by
    simpa [unit281, neg8, neg10, neg11, neg13, neg14, neg15] using c2875
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit225, neg10, neg13, neg14, neg15] using c2876
  have unit228 : (z 228 = true) := by
    simpa [unit284, neg13, neg14] using c2836
  have unit282 : (z 282 = true) := by
    simpa [neg10, unit284] using c2733
  have unit224 : (z 224 = true) := by
    simpa [neg8, unit281, unit282] using c2636
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit282, unit224] using c2682
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c2776
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224, unit221, unit279, unit160, unit159, unit276, unit217, unit218, neg8, neg10, neg13] using c2877
  have unit166 : (z 166 = true) := by
    simpa [unit222, unit223, unit224] using c2578
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg10, unit225, unit227] using c2730
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit168] using c2618
  simpa [unit169, unit168, unit225, unit167] using c2674

theorem derive57_2879 (z : ℕ → Bool)
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2878 : ¬ (z 219 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    : ¬ (z 153 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit275 : (z 275 = true) := by
    simpa [neg7, neg6] using c2283
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg0, neg2, neg3, neg5, neg6, neg7, neg8, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c2878
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit219, neg8, unit275] using c2387
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg9, neg7, unit276] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, neg3] using c2279
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg6, neg5, unit217] using c2230
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, neg4] using c2124
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, neg1, neg0] using c1974
  simpa [unit155, unit154, unit156] using c2017

theorem derive57_2880 (z : ℕ → Bool)
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1842 : (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c2868 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2869 : ¬ (z 214 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 271 = true) ∨ (z 266 = true) ∨ (z 321 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 325 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c2879 : ¬ (z 153 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c2870 : ¬ (z 209 = true) ∨ (z 208 = true) ∨ (z 267 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 215 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 339 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1824 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 150 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1728 : (z 149 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1680 : (z 262 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1595 : (z 260 = true) ∨ (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 316 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c2529 : (z 165 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c429 : (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    : (z 322 = true) ∨ (z 273 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 269 = true) ∨ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit275 : (z 275 = true) := by
    simpa [neg8, neg1] using c2283
  have unit215 : (z 215 = true) := by
    simpa [neg1, neg3, neg7] using c2187
  have unit270 : (z 270 = true) := by
    simpa [neg4, neg7] using c2084
  have unit323 : (z 323 = true) := by
    simpa [neg5, neg6] using c1941
  have unit286 : (z 286 = true) := by
    simpa [neg13] using c2857
  have unit341 : ¬ (z 341 = true) := by
    simpa [neg14, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, neg14] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [neg11, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, neg11] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg10, unit337] using c2542
  have unit277 : ¬ (z 277 = true) := by
    simpa [neg15, neg9, unit335] using c2443
  have unit334 : (z 334 = true) := by
    simpa [unit335, neg10] using c2491
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg9, unit334] using c2392
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg15, neg10, unit338] using c2593
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg15, neg11, unit341] using c2743
  have unit287 : (z 287 = true) := by
    simpa [neg12, neg13] using c141
  have unit229 : (z 229 = true) := by
    simpa [neg14, unit286, unit287] using c40
  have unit230 : (z 230 = true) := by
    simpa [neg12, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit287, unit229] using c88
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit290 : (z 290 = true) := by
    simpa [neg13, neg12] using c191
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg0, unit323] using c1842
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg16, neg0, neg5] using c1893
  have unit320 : (z 320 = true) := by
    simpa [unit321, neg0] using c1791
  have unit214 : (z 214 = true) := by
    simpa [unit266, unit215, neg2, neg4] using c2868
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg7, unit215] using c2131
  have unit216 : (z 216 = true) := by
    simpa [unit215, neg3, unit214] using c2182
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit214, neg7, unit266, unit321, unit215, neg2, neg4, neg6] using c2869
  have unit211 : (z 211 = true) := by
    simpa [unit212, neg4, unit213] using c2031
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit263, unit321, unit320] using c1745
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg2, unit212] using c1981
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg6, unit211, neg4] using c1988
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit319, unit320] using c1692
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit317 : (z 317 = true) := by
    simpa [unit318, unit319] using c1641
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit211, unit212, unit216, unit214, unit215, neg1, neg8, unit277, unit332, unit280, unit335, unit283, unit338, neg11, unit285, unit229, neg14] using c2879
  have unit209 : (z 209 = true) := by
    simpa [unit153, unit210, unit211] using c1928
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit267, unit210, unit211, unit212, unit216, unit275, unit215, neg8, unit277, unit332, unit280, neg10, unit283, neg11] using c2870
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit265, unit209] using c1831
  have unit264 : (z 264 = true) := by
    simpa [neg0, unit266, unit208] using c1835
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit266, unit208, unit210] using c1880
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit264, unit208] using c1781
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c1734
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c1867
  have unit154 : (z 154 = true) := by
    simpa [unit153, unit152] using c1917
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c1683
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit208] using c1824
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit153, unit154, unit211] using c1973
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c1768
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c2018
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c1717
  have unit205 : (z 205 = true) := by
    simpa [unit149, unit206, unit207] using c1728
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c2067
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit262, unit148, unit206] using c1680
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit205] using c1674
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, unit214] using c2123
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit205] using c1626
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit204, unit262, unit261] using c1637
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c1618
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c2168
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c1575
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit260, unit261] using c1584
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit260, unit318, unit317] using c1595
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c1533
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c1567
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c2217
  have unit217 : (z 217 = true) := by
    simpa [unit159, unit216, unit215] using c2229
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit217] using c2273
  have unit201 : (z 201 = true) := by
    simpa [unit259, unit203, unit145] using c1527
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit316, unit317] using c1542
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit202] using c1524
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg8, unit160, unit216] using c2280
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c2318
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c2367
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit258, unit202] using c1481
  have unit257 : (z 257 = true) := by
    simpa [unit315, unit259, unit201] using c1485
  have unit314 : (z 314 = true) := by
    simpa [unit315, unit316] using c1491
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c1468
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, unit217] using c2326
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c2375
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit218, neg8, unit275] using c2336
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit220] using c2423
  have unit221 : (z 221 = true) := by
    simpa [unit277, unit219, unit163] using c2427
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit257, unit201] using c1431
  have unit256 : (z 256 = true) := by
    simpa [unit257, unit314, unit258] using c1439
  have unit313 : (z 313 = true) := by
    simpa [neg16, unit315, unit257] using c1443
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c1417
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c2433
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c2468
  have unit166 : (z 166 = true) := by
    simpa [unit165, unit164] using c2517
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit278, unit220] using c2482
  have unit279 : (z 279 = true) := by
    simpa [unit335, unit277, unit221] using c2485
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit256, unit200] using c1381
  have unit255 : (z 255 = true) := by
    simpa [unit256, unit313, unit257] using c1389
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg15, unit256, unit314] using c1396
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit199] using c1374
  have unit223 : (z 223 = true) := by
    simpa [unit165, unit222, unit221] using c2529
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit223] using c2573
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit280, unit166, unit222] using c2580
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c2584
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit312, unit198, unit256] using c1338
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit255, unit199] using c1331
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit312, unit313] using c1342
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1318
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c2618
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c2626
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c2675
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c2633
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, unit255] using c1284
  have unit196 : (z 196 = true) := by
    simpa [unit140, unit197, unit198] using c1278
  have unit310 : (z 310 = true) := by
    simpa [unit311, unit312] using c1291
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1267
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c2667
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c2734
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c1233
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit253, unit311, unit310] using c1245
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, unit196] using c1224
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit253, unit139, unit197] using c1230
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit226] using c2723
  have unit227 : (z 227 = true) := by
    simpa [unit283, unit225, unit169] using c2727
  have unit228 : (z 228 = true) := by
    simpa [unit284, unit285, unit229] using c2836
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit309, unit310] using c1192
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c1176
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit195, unit253, unit252] using c1187
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c2768
  have unit172 : (z 172 = true) := by
    simpa [unit228, unit285, unit227] using c2832
  have unit307 : (z 307 = true) := by
    simpa [unit308, unit309] using c1141
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1117
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c1125
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c1134
  have unit115 : (z 115 = true) := by
    simpa [unit171, unit170] using c2817
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit229, unit228] using c28
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, unit193] using c1074
  have unit192 : (z 192 = true) := by
    simpa [unit250, unit194, unit136] using c1077
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c1083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit250, unit308, unit307] using c1095
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit171, unit115, unit172] using c19
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit230, unit172] using c80
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit231, unit173] using c132
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1018
  have unit191 : (z 191 = true) := by
    simpa [unit135, unit192, unit193] using c1028
  have unit248 : (z 248 = true) := by
    simpa [unit306, unit250, unit192] using c1035
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit307] using c1042
  have unit304 : (z 304 = true) := by
    simpa [neg16, unit306, unit248] using c993
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c66
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg12, unit174, unit230] using c138
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg13, unit175, unit231] using c188
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c967
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit248, unit192] using c981
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit305, unit191, unit249] using c988
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c117
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit232, unit118, unit174] using c180
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c233
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit233, neg13, unit290] using c244
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit134, unit133, unit190] using c924
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit247, unit133, unit191] using c930
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c934
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit247, unit305, unit304] using c945
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit175] using c173
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c226
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c275
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, unit233, unit234] using c286
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c868
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c876
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c883
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit301 : (z 301 = true) := by
    simpa [neg16, unit303, unit245] using c843
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c218
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit132] using c817
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c825
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit188, unit246, unit245] using c837
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit244, unit302, unit301] using c795
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c267
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit131, unit130, unit187] using c774
  have unit186 : (z 186 = true) := by
    simpa [unit244, unit188, unit130] using c777
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c784
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c742
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit178] using c323
  have unit179 : (z 179 = true) := by
    simpa [unit235, unit177, unit121] using c327
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit185 : (z 185 = true) := by
    simpa [unit129, unit186, unit187] using c728
  have unit241 : (z 241 = true) := by
    simpa [unit299, unit243, unit185] using c685
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit180 : (z 180 = true) := by
    simpa [unit122, unit179, unit178] using c379
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit297 : (z 297 = true) := by
    simpa [neg15, unit299, unit241] using c643
  have unit181 : (z 181 = true) := by
    simpa [unit123, unit180, unit179] using c429
  have unit239 : (z 239 = true) := by
    simpa [unit295, unit296, unit297] using c544
  simpa [unit295, unit181, unit237, unit239] using c488

theorem derive57_2881 (z : ℕ → Bool)
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c2044 : (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2140 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c2866 : ¬ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 333 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2880 : (z 322 = true) ∨ (z 273 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 269 = true) ∨ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c1895 : (z 266 = true) ∨ (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 322 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    : (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit286 : (z 286 = true) := by
    simpa [neg8] using c2857
  have unit341 : ¬ (z 341 = true) := by
    simpa [neg9, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, neg9] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [neg6, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, neg6] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg5, unit337] using c2542
  have unit334 : (z 334 = true) := by
    simpa [unit335, neg5] using c2491
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg4, unit334] using c2392
  have unit331 : (z 331 = true) := by
    simpa [unit332, neg4] using c2341
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg3, unit331] using c2242
  have unit328 : (z 328 = true) := by
    simpa [unit329, neg3] using c2191
  have unit271 : (z 271 = true) := by
    simpa [unit329, unit328, neg2] using c2145
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg10, neg3, unit332] using c2293
  have unit277 : ¬ (z 277 = true) := by
    simpa [neg10, neg4, unit335] using c2443
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg0, neg1] using c1992
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg1, neg2] using c2044
  have unit323 : (z 323 = true) := by
    simpa [unit324, neg0] using c1941
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit271] using c2084
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit328, unit270] using c2140
  have unit268 : (z 268 = true) := by
    simpa [unit269, neg1, unit270] using c2039
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271, unit274, unit329, unit277, neg4] using c2866
  have unit215 : (z 215 = true) := by
    simpa [unit273, unit272, unit271] using c2187
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c2283
  have unit322 : (z 322 = true) := by
    simpa [unit273, unit268, unit272, unit269, unit324, neg0, unit271, unit274, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c2880
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit323, unit322] using c1895
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit268] using c1934
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit324, unit266, unit268] using c1938
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, unit267, unit269] using c1988
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit269] using c2031
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c2076
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit214, unit215, unit272] using c2181
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c2226
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit216] using c2275
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, unit275] using c2331
  have unit276 : (z 276 = true) := by
    simpa [unit332, unit274, unit218] using c2335
  simpa [unit219, unit277, unit276, unit275] using c2387

theorem derive57_2882 (z : ℕ → Bool)
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2097 : (z 326 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 328 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2881 : (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    : ¬ (z 327 = true) ∨ (z 330 = true) ∨ (z 333 = true) ∨ (z 336 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg4, neg5, neg6, neg7, neg8, neg9] using c2864
  have unit286 : (z 286 = true) := by
    simpa [neg5] using c2857
  have unit341 : ¬ (z 341 = true) := by
    simpa [neg6, unit286] using c2842
  have unit340 : (z 340 = true) := by
    simpa [unit341, neg6] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg3, unit337] using c2542
  have unit334 : (z 334 = true) := by
    simpa [unit335, neg3] using c2491
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg2, unit334] using c2392
  have unit331 : (z 331 = true) := by
    simpa [unit332, neg2] using c2341
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg1, unit331] using c2242
  have unit328 : (z 328 = true) := by
    simpa [unit329, neg1] using c2191
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg7, neg1, unit332] using c2293
  have unit326 : (z 326 = true) := by
    simpa [neg0, neg9, unit328] using c2097
  have unit271 : (z 271 = true) := by
    simpa [unit329, unit328, neg0] using c2145
  have unit325 : (z 325 = true) := by
    simpa [unit326, neg0, neg1, neg2, neg3, unit339, neg4, neg5, neg6, neg7, neg8] using c2881
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg8, unit325, neg0] using c2046
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, neg0, unit271] using c2089
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit270, unit271, unit328] using c2139
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c2184
  simpa [unit273, unit272, unit274] using c2233

theorem derive57_2883 (z : ℕ → Bool)
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    : ¬ (z 212 = true) ∨ (z 160 = true) ∨ ¬ (z 214 = true) ∨ (z 270 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg3, neg0, neg2] using c2080
  have unit213 : (z 213 = true) := by
    simpa [neg0, neg2] using c2076
  have unit157 : (z 157 = true) := by
    simpa [neg4, neg2, unit213] using c2129
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, neg2] using c2123
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c2168
  simpa [unit159, unit158, neg1] using c2217

theorem derive57_2886 (z : ℕ → Bool)
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2875 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2876 : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg0, neg3, neg2] using c2486
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg0, neg1] using c2476
  have unit281 : (z 281 = true) := by
    simpa [neg4, unit279] using c2583
  have unit223 : (z 223 = true) := by
    simpa [unit222, neg0] using c2525
  have unit225 : (z 225 = true) := by
    simpa [unit281, neg4, neg5, neg6, neg7, neg8, neg9] using c2875
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit225, neg5, neg7, neg8, neg9] using c2876
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit225] using c2626
  have unit228 : (z 228 = true) := by
    simpa [unit284, neg7, neg8] using c2836
  have unit282 : (z 282 = true) := by
    simpa [neg5, unit284] using c2733
  have unit166 : (z 166 = true) := by
    simpa [unit222, unit223, unit224] using c2578
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit282, unit224] using c2682
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c2776
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg5, unit225, unit227] using c2730
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit168] using c2618
  simpa [unit169, unit168, unit225, unit167] using c2674

theorem derive57_2887 (z : ℕ → Bool)
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2320 : (z 104 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    : ¬ (z 161 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) ∨ (z 160 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit163 : (z 163 = true) := by
    simpa [neg8, neg7, neg5] using c2428
  have unit162 : (z 162 = true) := by
    simpa [neg0, unit163] using c2368
  have unit105 : ¬ (z 105 = true) := by
    simpa [neg8, neg0, unit163] using c2372
  have unit104 : (z 104 = true) := by
    simpa [neg6, neg0, unit162] using c2320
  have unit164 : (z 164 = true) := by
    simpa [unit163, neg7, unit162] using c2424
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit105, unit104] using c2360
  have unit165 : (z 165 = true) := by
    simpa [unit164, neg5, unit163] using c2474
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit105] using c2409
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg4, unit164] using c2524
  have unit167 : (z 167 = true) := by
    simpa [unit166, neg3, unit165] using c2574
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit106, unit107, unit164] using c2465
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg9, unit166, neg4] using c2580
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, unit107] using c2510
  have unit226 : (z 226 = true) := by
    simpa [neg2, unit224] using c2675
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c2559
  have unit227 : (z 227 = true) := by
    simpa [unit226, neg1] using c2776
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit224, unit110, unit166] using c2622
  have unit169 : (z 169 = true) := by
    simpa [neg2, unit226, unit227] using c2728
  simpa [unit168, unit167, unit169] using c2668

theorem derive57_2888 (z : ℕ → Bool)
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2886 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2887 : ¬ (z 161 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) ∨ (z 160 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ (z 280 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    : (z 219 = true) ∨ ¬ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg0, neg5, neg3] using c2387
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg0, neg3, neg1] using c2332
  have unit278 : (z 278 = true) := by
    simpa [neg5, unit276] using c2433
  have unit220 : (z 220 = true) := by
    simpa [neg0, unit218] using c2375
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg4, neg2, unit218] using c2277
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit278, neg5, neg6, neg8, neg9, neg11, neg12, neg13] using c2886
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit278, unit220] using c2482
  have unit279 : (z 279 = true) := by
    simpa [neg7, neg5, unit221] using c2485
  have unit163 : (z 163 = true) := by
    simpa [neg0, unit220, unit221] using c2428
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit279, unit221] using c2532
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg6, unit279] using c2584
  have unit282 : (z 282 = true) := by
    simpa [unit281, neg6] using c2633
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg10, unit281, neg8] using c2685
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg8, unit282] using c2734
  have unit228 : (z 228 = true) := by
    simpa [unit284, neg11, neg12] using c2836
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit228, unit225, unit223, unit222, unit221, unit160, unit220, neg0, neg6] using c2887
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c2317
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit220, unit162] using c2424
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit221, unit163] using c2474
  have unit166 : (z 166 = true) := by
    simpa [unit165, unit222, unit164] using c2524
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit223, unit165] using c2574
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg6, unit166, unit222] using c2580
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c2675
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c2776
  have unit169 : (z 169 = true) := by
    simpa [unit225, unit226, unit227] using c2728
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  simpa [unit168, unit167, unit169] using c2668

theorem derive57_2889 (z : ℕ → Bool)
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    : ¬ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit164 : (z 164 = true) := by
    simpa [neg1, neg0, neg3] using c2479
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg6, neg5, neg0] using c2430
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  simpa [unit162, unit161, neg4, neg2] using c2324

theorem derive57_2890 (z : ℕ → Bool)
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg0, neg2] using c2468
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg0] using c2517
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, neg1] using c2573
  have unit224 : (z 224 = true) := by
    simpa [neg5, neg4, unit166] using c2577
  simpa [unit167, neg3, unit224, neg1] using c2629

theorem derive57_2891 (z : ℕ → Bool)
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c2578 : (z 166 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2522 : (z 222 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    : ¬ (z 224 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ (z 222 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit223 : (z 223 = true) := by
    simpa [neg6, neg3] using c2525
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg5, neg0] using c2676
  have unit167 : (z 167 = true) := by
    simpa [neg5, neg0, unit223] using c2629
  have unit166 : (z 166 = true) := by
    simpa [neg6, unit223, neg0] using c2578
  have unit227 : (z 227 = true) := by
    simpa [unit226, neg5] using c2725
  have unit170 : (z 170 = true) := by
    simpa [unit226, unit227, neg4] using c2778
  have unit168 : (z 168 = true) := by
    simpa [unit167, neg0, unit166] using c2624
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg6, neg1, unit166] using c2522
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit170] using c2718
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit226, unit168, unit170] using c2722
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg3, neg2, unit165] using c2472
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg5, unit167, unit169] using c2672
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c2509
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit167, unit109] using c2616
  simpa [unit111, unit110, unit112] using c2659

theorem derive57_2892 (z : ℕ → Bool)
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c2888 : (z 219 = true) ∨ ¬ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2278 : (z 160 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2889 : ¬ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c2891 : ¬ (z 224 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ (z 222 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2577 : (z 280 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    : (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit337 : (z 337 = true) := by
    simpa [neg9, neg10] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg7, unit337] using c2542
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg1] using c2225
  have unit219 : (z 219 = true) := by
    simpa [unit217, neg0, neg2, neg3, neg4, neg6, unit335, neg8, neg9, neg10, neg11, neg12, neg13] using c2888
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit219] using c2326
  have unit276 : (z 276 = true) := by
    simpa [neg5, neg3, unit218] using c2335
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit276, unit218] using c2382
  have unit160 : (z 160 = true) := by
    simpa [neg0, unit217, unit218] using c2278
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg4, unit276] using c2434
  have unit279 : (z 279 = true) := by
    simpa [unit278, neg4] using c2483
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg7, unit278, neg6] using c2535
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg6, unit279] using c2584
  have unit282 : (z 282 = true) := by
    simpa [unit281, neg6] using c2633
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg10, unit281, neg8] using c2685
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg8, unit282] using c2734
  have unit228 : (z 228 = true) := by
    simpa [unit284, neg11, neg12] using c2836
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit160, unit220, unit218, unit219, neg4] using c2889
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, unit219] using c2429
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c2525
  have unit164 : (z 164 = true) := by
    simpa [unit223, unit163, unit225, unit222, neg6] using c2890
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit164, unit163, unit221, unit228, unit225, unit222] using c2891
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c2675
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg6, unit222, unit224] using c2577
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c2776
  have unit169 : (z 169 = true) := by
    simpa [unit225, unit226, unit227] using c2728
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  simpa [unit167, unit166, unit168] using c2617

theorem derive57_2893 (z : ℕ → Bool)
    (c2886 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 220 = true) ∨ (z 221 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg1, neg0, neg7, neg8, neg9, neg10, neg12, neg13, neg14] using c2886
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg1, neg0] using c2476
  have unit163 : (z 163 = true) := by
    simpa [neg1, neg0, neg2] using c2429
  have unit279 : (z 279 = true) := by
    simpa [unit278, neg7] using c2483
  have unit276 : (z 276 = true) := by
    simpa [neg7, unit278] using c2433
  have unit223 : (z 223 = true) := by
    simpa [unit222, neg1] using c2525
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg8, unit279] using c2584
  have unit218 : (z 218 = true) := by
    simpa [neg2, unit276, neg0] using c2381
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg11, unit281, neg9] using c2685
  have unit217 : (z 217 = true) := by
    simpa [unit218, neg5, neg2] using c2331
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg6, neg3, unit218] using c2280
  have unit164 : (z 164 = true) := by
    simpa [unit223, unit163, unit225, unit222, neg8] using c2890
  have unit159 : (z 159 = true) := by
    simpa [neg4, neg3, unit217] using c2228
  have unit162 : (z 162 = true) := by
    simpa [unit163, neg0, unit164] using c2423
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c2268
  simpa [unit161, unit162, neg2, unit163] using c2373

theorem derive57_2894 (z : ℕ → Bool)
    (c2892 : (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2893 : ¬ (z 220 = true) ∨ (z 221 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2875 : (z 225 = true) ∨ ¬ (z 281 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2876 : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    : (z 221 = true) ∨ ¬ (z 219 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit216 : (z 216 = true) := by
    simpa [neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14] using c2892
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg0, neg1, unit216, neg2, neg3, neg4, neg5, neg7, neg9, neg10, neg11, neg12, neg13, neg14] using c2893
  have unit222 : (z 222 = true) := by
    simpa [neg0, unit220] using c2475
  have unit278 : (z 278 = true) := by
    simpa [neg8, neg7, unit222] using c2535
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg5, unit278] using c2434
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg0, neg5, unit278] using c2486
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg6, neg4, unit276] using c2335
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit276, unit218, unit220] using c2377
  have unit281 : (z 281 = true) := by
    simpa [neg7, unit279] using c2583
  have unit225 : (z 225 = true) := by
    simpa [unit281, neg7, neg9, neg10, neg12, neg13, neg14] using c2875
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit225, neg9, neg12, neg13, neg14] using c2876
  have unit282 : (z 282 = true) := by
    simpa [neg9, unit284] using c2733
  have unit224 : (z 224 = true) := by
    simpa [neg7, unit281, unit282] using c2636
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg7, unit222, unit224] using c2580
  have unit165 : (z 165 = true) := by
    simpa [neg0, unit222, unit223] using c2528
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  simpa [unit163, unit162, unit164] using c2417

theorem derive57_2895 (z : ℕ → Bool)
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c2873 : ¬ (z 279 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 278 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ (z 277 = true) ∨ (z 280 = true))
    (c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    : ¬ (z 278 = true) ∨ (z 163 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true) ∨ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg8, neg0] using c2434
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg9, neg7, unit276] using c2335
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, neg4] using c2326
  have unit162 : (z 162 = true) := by
    simpa [unit218, neg4, neg3] using c2378
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg2, neg0, unit218, neg4, neg8, neg10] using c2873
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg6, neg5, unit217] using c2227
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg1, unit162, neg4] using c2374
  simpa [unit160, unit159, unit161] using c2267

theorem derive57_2896 (z : ℕ → Bool)
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2894 : (z 221 = true) ∨ ¬ (z 219 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2895 : ¬ (z 278 = true) ∨ (z 163 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true) ∨ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    : ¬ (z 219 = true) ∨ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit275 : (z 275 = true) := by
    simpa [neg3, neg2] using c2283
  have unit337 : (z 337 = true) := by
    simpa [neg9, neg10] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg7, unit337] using c2542
  have unit221 : (z 221 = true) := by
    simpa [neg0, neg1, unit275, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2894
  have unit220 : (z 220 = true) := by
    simpa [neg0, unit221] using c2426
  have unit279 : (z 279 = true) := by
    simpa [unit335, neg4, unit221] using c2485
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg4, neg0, unit221] using c2430
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg6, unit279] using c2584
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg10, unit281, neg8] using c2685
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit163, unit279, unit220, neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c2895
  have unit222 : ¬ (z 222 = true) := by
    simpa [neg7, unit278, neg6] using c2535
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c2526
  have unit164 : (z 164 = true) := by
    simpa [unit222, unit221, unit220] using c2479
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit281, unit223, unit225] using c2627
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, unit221] using c2473
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c2518
  simpa [unit166, unit165, unit167] using c2567

theorem derive57_2897 (z : ℕ → Bool)
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2892 : (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2896 : ¬ (z 219 = true) ∨ (z 215 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2886 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 280 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2565 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 110 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2621 : (z 110 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    : (z 273 = true) ∨ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 332 = true) ∨ (z 280 = true) ∨ (z 336 = true) ∨ (z 283 = true) ∨ (z 338 = true) ∨ (z 339 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit337 : (z 337 = true) := by
    simpa [neg9, neg10] using c2641
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg7, unit337] using c2542
  have unit275 : (z 275 = true) := by
    simpa [neg2, neg0] using c2283
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg3, neg1, neg0] using c2185
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit275, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2892
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit215, neg0, neg2, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2896
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit219, neg4, unit275] using c2387
  have unit278 : (z 278 = true) := by
    simpa [neg4, unit276] using c2433
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg5, neg2, unit276] using c2335
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c2375
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit159 : (z 159 = true) := by
    simpa [unit215, unit216, unit217] using c2228
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit278, neg4, neg6, neg8, neg9, neg11, neg12, neg13] using c2886
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit217, unit159] using c2274
  have unit279 : (z 279 = true) := by
    simpa [unit335, neg4, unit221] using c2485
  have unit163 : (z 163 = true) := by
    simpa [unit219, unit220, unit221] using c2428
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit278, unit220] using c2482
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit219, unit161, unit163] using c2372
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg6, unit279] using c2584
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit163] using c2368
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit279, unit221] using c2532
  have unit282 : (z 282 = true) := by
    simpa [unit281, neg6] using c2633
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg10, unit281, neg8] using c2685
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit218, unit160, unit162] using c2322
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit220, unit162] using c2424
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg8, unit282] using c2734
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c2359
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit221, unit163] using c2474
  have unit228 : (z 228 = true) := by
    simpa [unit284, neg11, neg12] using c2836
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, unit163] using c2415
  have unit166 : (z 166 = true) := by
    simpa [unit165, unit222, unit164] using c2524
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit223, unit165] using c2574
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c2460
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c2509
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg6, unit166, unit222] using c2580
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit166] using c2565
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c2675
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c2610
  have unit168 : (z 168 = true) := by
    simpa [unit110, unit167, unit166] using c2621
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit284, unit226, unit228] using c2780
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit226, unit168] using c2724
  simpa [unit111, unit169, unit168, unit167] using c2671

theorem derive57_2898 (z : ℕ → Bool)
    (c2522 : (z 222 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2571 : (z 109 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2370 : (z 105 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c2320 : (z 104 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 166 = true) ∨ (z 160 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 167 = true) ∨ (z 222 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg7, neg4, neg0] using c2522
  have unit109 : (z 109 = true) := by
    simpa [neg6, neg0, neg3] using c2571
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c2510
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, neg5] using c2416
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit161 : (z 161 = true) := by
    simpa [unit105, neg2, neg5] using c2370
  simpa [unit104, neg1, unit161, neg2] using c2320

theorem derive57_2899 (z : ℕ → Bool)
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2898 : ¬ (z 166 = true) ∨ (z 160 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 167 = true) ∨ (z 222 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2815 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 58 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c115 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 61 = true))
    (c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2219 : (z 216 = true) ∨ (z 158 = true) ∨ (z 160 = true) ∨ ¬ (z 102 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2127 : (z 271 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 157 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c471 : (z 67 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c1922 : (z 210 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1916 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 95 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1860 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1809 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c719 : (z 186 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 72 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c1766 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 92 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1769 : (z 207 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 93 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c1710 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1720 : (z 92 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c844 : (z 245 = true) ∨ (z 301 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 303 = true))
    (c1659 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1670 : (z 91 = true) ∨ (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 149 = true))
    (c1677 : (z 262 = true) ∨ (z 204 = true) ∨ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c1616 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 89 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c1560 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1570 : (z 89 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1520 : (z 88 = true) ∨ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    : (z 215 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 218 = true) ∨ ¬ (z 293 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ ¬ (z 228 = true) ∨ (z 222 = true) ∨ (z 219 = true) ∨ ¬ (z 273 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 274 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit217 : (z 217 = true) := by
    simpa [neg5, neg19] using c2325
  have unit234 : (z 234 = true) := by
    simpa [neg8, neg9] using c233
  have unit170 : (z 170 = true) := by
    simpa [neg15, neg14, neg17] using c2778
  have unit325 : (z 325 = true) := by
    simpa [neg22, neg23] using c2041
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg0, neg21, neg20] using c2186
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg0, neg20, unit217] using c2231
  have unit270 : (z 270 = true) := by
    simpa [neg21, unit272] using c2133
  have unit214 : (z 214 = true) := by
    simpa [neg0, unit216] using c2175
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg24, unit216, neg5] using c2277
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit160, neg1, neg2, neg3, neg4, neg16, neg18] using c2898
  have unit168 : (z 168 = true) := by
    simpa [neg16, unit166] using c2617
  have unit108 : (z 108 = true) := by
    simpa [unit166, neg2, neg3] using c2521
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit170] using c2718
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg15, unit168, unit170] using c2722
  have unit171 : (z 171 = true) := by
    simpa [unit170, neg14, unit169] using c2774
  have unit111 : (z 111 = true) := by
    simpa [neg16, unit168, unit169] using c2670
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit115 : (z 115 = true) := by
    simpa [unit171, neg17, unit170] using c2824
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c2710
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit116 : (z 116 = true) := by
    simpa [unit115, neg13, unit171] using c20
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c2759
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit113, unit114, unit171] using c2815
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, neg2] using c2516
  have unit117 : (z 117 = true) := by
    simpa [unit116, neg12, unit115] using c72
  have unit118 : (z 118 = true) := by
    simpa [unit117, neg11, unit116] using c124
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit58, unit114] using c6
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c2460
  have unit119 : (z 119 = true) := by
    simpa [unit118, neg10, unit117] using c174
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg9, unit118, neg11] using c180
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c57
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg8, unit119, neg10] using c230
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c275
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, unit117] using c115
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg19, unit105, neg4] using c2372
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, neg1] using c2366
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg8, unit234] using c286
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg7, unit178, unit234] using c338
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c160
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, neg7, neg6] using c394
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c209
  have unit120 : (z 120 = true) := by
    simpa [unit62, unit119, unit118] using c221
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, neg6] using c442
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit177, unit63, unit119] using c272
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit120] using c265
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit158 : (z 158 = true) := by
    simpa [unit216, unit160, unit102] using c2219
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit121, unit177, unit178] using c328
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c367
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c359
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit123] using c415
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit213 : (z 213 = true) := by
    simpa [neg21, neg0, unit157] using c2127
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, unit236, unit237] using c436
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit122, unit66] using c419
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit125 : (z 125 = true) := by
    simpa [unit67, unit124, unit123] using c471
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit269 : (z 269 = true) := by
    simpa [neg23, neg21, unit213] using c2085
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, unit181, unit237] using c488
  have unit182 : (z 182 = true) := by
    simpa [unit238, unit180, unit124] using c477
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit126 : (z 126 = true) := by
    simpa [unit68, unit125, unit124] using c521
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit154 : (z 154 = true) := by
    simpa [unit98, unit155, unit156] using c2020
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg22, unit212, unit270] using c2038
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit239, unit125, unit181] using c530
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit154, unit212] using c1980
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg22, unit325] using c1995
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit183, unit239, unit240] using c586
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit183, unit69, unit125] using c572
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit210, unit96, unit154] using c1922
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit153] using c1916
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit267, unit153, unit211] using c1930
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c1868
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c1860
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit209, unit267, unit266] using c1887
  have unit322 : (z 322 = true) := by
    simpa [neg26, unit324, unit266] using c1893
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit128, unit184, unit185] using c678
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c1817
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit151, unit209, unit208] using c1829
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c1809
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit265, unit323, unit322] using c1845
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit130 : (z 130 = true) := by
    simpa [unit186, unit128, unit72] using c719
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit150] using c1766
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit264, unit150, unit208] using c1780
  have unit149 : (z 149 = true) := by
    simpa [unit207, unit151, unit93] using c1769
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit321, unit322] using c1792
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit131 : (z 131 = true) := by
    simpa [unit73, unit130, unit129] using c771
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c1710
  have unit148 : (z 148 = true) := by
    simpa [unit92, unit149, unit150] using c1720
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit207] using c1725
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit206, unit264, unit263] using c1737
  have unit319 : (z 319 = true) := by
    simpa [neg26, unit321, unit263] using c1743
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit189 : (z 189 = true) := by
    simpa [unit245, unit187, unit131] using c827
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit245, unit301, unit302] using c844
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1659
  have unit147 : (z 147 = true) := by
    simpa [unit91, unit148, unit149] using c1670
  have unit204 : (z 204 = true) := by
    simpa [unit262, unit206, unit148] using c1677
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit147] using c1616
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit261, unit147, unit205] using c1630
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit204, unit148] using c1623
  have unit260 : (z 260 = true) := by
    simpa [unit318, unit262, unit204] using c1635
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1560
  have unit145 : (z 145 = true) := by
    simpa [unit89, unit146, unit147] using c1570
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c1576
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit203, unit261, unit260] using c1587
  have unit316 : (z 316 = true) := by
    simpa [neg26, unit318, unit260] using c1593
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit191, unit133] using c974
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit144 : (z 144 = true) := by
    simpa [unit88, unit145, unit146] using c1520
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c1525
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit259, unit317, unit316] using c1545
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, unit260] using c1534
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit257 : (z 257 = true) := by
    simpa [unit315, unit259, unit201] using c1485
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit315, unit316] using c1492
  have unit200 : (z 200 = true) := by
    simpa [unit258, unit202, unit144] using c1477
  have unit256 : (z 256 = true) := by
    simpa [unit314, unit258, unit200] using c1435
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit313 : (z 313 = true) := by
    simpa [neg26, unit315, unit257] using c1443
  have unit255 : (z 255 = true) := by
    simpa [unit256, unit313, unit257] using c1389
  have unit312 : (z 312 = true) := by
    simpa [neg25, unit314, unit256] using c1393
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit137, unit193, unit194] using c1128
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit312, unit256] using c1339
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  simpa [unit196, unit252, unit253, unit254] using c1236

theorem derive57_2900 (z : ℕ → Bool)
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2899 : (z 215 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 218 = true) ∨ ¬ (z 293 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ ¬ (z 228 = true) ∨ (z 222 = true) ∨ (z 219 = true) ∨ ¬ (z 273 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 274 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true))
    (c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2565 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 110 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2116 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 99 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2060 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2715 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 113 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c2009 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    (c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1966 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 96 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1910 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c1920 : (z 96 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 154 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c20 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c1859 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c1870 : (z 95 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1816 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 93 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1760 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1709 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c1743 : (z 344 = true) ∨ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 263 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c221 : (z 62 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1669 : (z 205 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 91 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1666 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 90 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1627 : (z 261 = true) ∨ (z 203 = true) ∨ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1610 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c324 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 120 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1559 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1523 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 146 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true))
    (c1516 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 87 = true))
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1497 : (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 316 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    (c1460 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c544 : (z 239 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 297 = true))
    (c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1366 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 84 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    (c619 : (z 184 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 70 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1270 : (z 83 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1222 : (z 196 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1216 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 81 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1069 : (z 193 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 79 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c922 : (z 190 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    : ¬ (z 220 = true) ∨ ¬ (z 293 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 222 = true) ∨ (z 219 = true) ∨ ¬ (z 273 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 274 = true) ∨ (z 330 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit234 : (z 234 = true) := by
    simpa [neg3, neg4] using c233
  have unit170 : (z 170 = true) := by
    simpa [neg10, neg9, neg13] using c2778
  have unit325 : (z 325 = true) := by
    simpa [neg18, neg19] using c2041
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg15, neg0] using c2376
  have unit163 : (z 163 = true) := by
    simpa [neg15, neg0, neg12] using c2428
  have unit164 : (z 164 = true) := by
    simpa [neg14, neg12, neg0] using c2479
  have unit217 : (z 217 = true) := by
    simpa [unit218, neg15] using c2325
  have unit165 : (z 165 = true) := by
    simpa [unit164, neg12, unit163] using c2474
  have unit162 : (z 162 = true) := by
    simpa [unit163, neg0, unit164] using c2423
  have unit215 : (z 215 = true) := by
    simpa [unit162, unit165, unit164, unit163, unit218, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg22, neg23] using c2899
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit217] using c2226
  have unit272 : (z 272 = true) := by
    simpa [neg21, neg20, unit216] using c2235
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg17, unit272] using c2134
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit162] using c2318
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit218, unit160, unit162] using c2322
  have unit269 : (z 269 = true) := by
    simpa [unit270, neg17] using c2083
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit105 : ¬ (z 105 = true) := by
    simpa [neg15, unit161, unit163] using c2372
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c2359
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit104, unit103, unit160] using c2266
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, unit163] using c2415
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit103] using c2210
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c2460
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c2509
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit214, unit158] using c2123
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg17, unit157, unit215] using c2130
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2159
  have unit166 : (z 166 = true) := by
    simpa [unit108, unit165, unit164] using c2521
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit166] using c2565
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit157] using c2116
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg11, unit166] using c2618
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c2610
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2060
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit169 : (z 169 = true) := by
    simpa [unit168, neg11] using c2667
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c2659
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, unit169] using c2715
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg18, unit325] using c1995
  have unit97 : (z 97 = true) := by
    simpa [unit98, unit99] using c2009
  have unit154 : (z 154 = true) := by
    simpa [unit98, unit155, unit156] using c2020
  have unit171 : (z 171 = true) := by
    simpa [unit170, neg9, unit169] using c2774
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c2760
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit154] using c1966
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit210 : (z 210 = true) := by
    simpa [unit268, unit212, unit154] using c1977
  have unit115 : (z 115 = true) := by
    simpa [unit171, neg13, unit170] using c2824
  have unit58 : (z 58 = true) := by
    simpa [unit114, unit113] using c2809
  have unit322 : (z 322 = true) := by
    simpa [neg23, unit324, unit266] using c1893
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c1910
  have unit152 : (z 152 = true) := by
    simpa [unit96, unit153, unit154] using c1920
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit267, unit153, unit211] using c1930
  have unit116 : (z 116 = true) := by
    simpa [unit115, neg8, unit171] using c20
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit114, unit58, unit115] using c11
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c1859
  have unit151 : (z 151 = true) := by
    simpa [unit95, unit152, unit153] using c1870
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit209, unit267, unit266] using c1887
  have unit117 : (z 117 = true) := by
    simpa [unit116, neg7, unit115] using c72
  have unit118 : (z 118 = true) := by
    simpa [unit117, neg6, unit116] using c124
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c58
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit208, unit94, unit152] using c1822
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit151] using c1816
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit265, unit323, unit322] using c1845
  have unit119 : (z 119 = true) := by
    simpa [unit118, neg5, unit117] using c174
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg4, unit118, neg6] using c180
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c109
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c1768
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit150, unit208, unit207] using c1779
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c1760
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit321, unit322] using c1792
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg3, unit119, neg5] using c230
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c275
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit118] using c165
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c1717
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c1726
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit206, unit264, unit263] using c1737
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c1709
  have unit319 : (z 319 = true) := by
    simpa [neg23, unit321, unit263] using c1743
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg3, unit234] using c286
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg2, unit178, unit234] using c338
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c210
  have unit120 : (z 120 = true) := by
    simpa [unit62, unit119, unit118] using c221
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit147 : (z 147 = true) := by
    simpa [unit205, unit149, unit91] using c1669
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit148] using c1666
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, neg2, neg1] using c394
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c259
  have unit121 : (z 121 = true) := by
    simpa [unit63, unit120, unit119] using c271
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit204, unit148] using c1623
  have unit260 : (z 260 = true) := by
    simpa [unit318, unit262, unit204] using c1635
  have unit203 : (z 203 = true) := by
    simpa [unit261, unit205, unit147] using c1627
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1610
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, neg1] using c442
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit121] using c315
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit178, unit120] using c324
  have unit179 : (z 179 = true) := by
    simpa [unit235, unit177, unit121] using c327
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit203, unit147] using c1573
  have unit316 : (z 316 = true) := by
    simpa [neg23, unit318, unit260] using c1593
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit260, unit204] using c1581
  have unit259 : (z 259 = true) := by
    simpa [unit317, unit261, unit203] using c1585
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1559
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c360
  have unit123 : (z 123 = true) := by
    simpa [unit65, unit122, unit121] using c371
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit236, unit122, unit178] using c380
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit202, unit146] using c1523
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit259, unit203] using c1531
  have unit315 : (z 315 = true) := by
    simpa [neg22, unit317, unit259] using c1543
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit316, unit260] using c1539
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit145] using c1516
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c409
  have unit124 : (z 124 = true) := by
    simpa [unit66, unit123, unit122] using c421
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit180, unit236, unit237] using c436
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit201, unit145] using c1473
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit258, unit202] using c1481
  have unit314 : (z 314 = true) := by
    simpa [unit315, neg24, unit316] using c1497
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit315, unit259] using c1489
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1460
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit124] using c465
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit181, unit67, unit123] using c472
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit237] using c484
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit200, unit144] using c1423
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit257, unit201] using c1431
  have unit256 : (z 256 = true) := by
    simpa [unit257, unit314, unit258] using c1439
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg23, unit257, unit315] using c1446
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1409
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c510
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit125, unit181, unit182] using c528
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit239, unit295, unit296] using c544
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit199, unit143] using c1373
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit256, unit200] using c1381
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit313, unit199, unit257] using c1388
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg22, unit256, unit314] using c1396
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit86, unit85, unit142] using c1366
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c559
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit183, unit239, unit240] using c586
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit297, unit296] using c592
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit198, unit142] using c1323
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit312, unit198, unit256] using c1338
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit255, unit141, unit199] using c1330
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit84, unit85] using c1310
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit127] using c615
  have unit128 : (z 128 = true) := by
    simpa [unit184, unit126, unit70] using c619
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit299 : (z 299 = true) := by
    simpa [unit298, unit297] using c641
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit254, unit140, unit198] using c1280
  have unit82 : (z 82 = true) := by
    simpa [unit83, unit84] using c1259
  have unit139 : (z 139 = true) := by
    simpa [unit83, unit140, unit141] using c1270
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c660
  have unit129 : (z 129 = true) := by
    simpa [unit71, unit128, unit127] using c671
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit184, unit128] using c677
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, unit298, unit299] using c694
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c1225
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit196, unit82, unit140] using c1222
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit83, unit82, unit139] using c1216
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit130 : (z 130 = true) := by
    simpa [unit72, unit129, unit128] using c721
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, unit299] using c742
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit138, unit196, unit195] using c1179
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit81, unit82] using c1160
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit187, unit129] using c774
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit301, unit187, unit243] using c788
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c1126
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit81] using c1109
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit245, unit131, unit187] using c830
  have unit135 : (z 135 = true) := by
    simpa [unit193, unit137, unit79] using c1069
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit135] using c968
  simpa [unit190, unit76, unit132, unit134] using c922

theorem derive57_2901 (z : ℕ → Bool)
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    : (z 107 = true) ∨ ¬ (z 106 = true) ∨ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg0, neg1] using c2460
  simpa [unit108, neg0, neg2] using c2509

theorem derive57_2903 (z : ℕ → Bool)
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    : ¬ (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true) ∨ ¬ (z 141 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit195 : (z 195 = true) := by
    simpa [neg0, neg2] using c1176
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg1, neg0, neg2] using c1180
  have unit139 : (z 139 = true) := by
    simpa [neg3, neg2, unit195] using c1229
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, neg2] using c1223
  simpa [unit140, unit139, neg4] using c1268

theorem derive57_2905 (z : ℕ → Bool)
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1079 : (z 136 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 139 = true) ∨ (z 249 = true) ∨ (z 194 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit192 : (z 192 = true) := by
    simpa [neg0, neg1] using c1026
  have unit135 : ¬ (z 135 = true) := by
    simpa [neg3, neg0, neg1] using c1030
  have unit136 : (z 136 = true) := by
    simpa [neg4, neg1, unit192] using c1079
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, neg1] using c1073
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  simpa [unit138, unit137, neg2] using c1167

theorem derive57_2908 (z : ℕ → Bool)
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : (z 255 = true) ∨ ¬ (z 253 = true) ∨ (z 197 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg2, neg0, neg1] using c1287
  have unit256 : (z 256 = true) := by
    simpa [neg0, unit254] using c1333
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, unit256, neg4] using c1389
  simpa [unit257, unit256, neg3] using c1434

theorem derive57_2909 (z : ℕ → Bool)
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2908 : (z 255 = true) ∨ ¬ (z 253 = true) ∨ (z 197 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 313 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    : ¬ (z 253 = true) ∨ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 313 = true) ∨ (z 314 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit199 : (z 199 = true) := by
    simpa [neg1, neg2] using c1325
  have unit255 : (z 255 = true) := by
    simpa [neg0, neg2, neg3, neg4] using c2908
  have unit254 : (z 254 = true) := by
    simpa [neg0, unit255] using c1284
  have unit256 : (z 256 = true) := by
    simpa [neg1, unit255, unit254] using c1337
  have unit257 : (z 257 = true) := by
    simpa [unit256, neg4, unit255] using c1390
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg5, unit256, neg3] using c1438
  have unit201 : (z 201 = true) := by
    simpa [neg6, neg3, unit257] using c1487
  simpa [unit200, unit199, unit201] using c1426

theorem derive57_2911 (z : ℕ → Bool)
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    : (z 248 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 250 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 299 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit304 : (z 304 = true) := by
    simpa [neg1, neg2] using c991
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, neg3] using c984
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg2, neg0, neg4] using c1035
  have unit246 : (z 246 = true) := by
    simpa [unit247, neg0] using c933
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit247, neg1, unit304] using c945
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, neg5] using c1026
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c975
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c841
  have unit300 : (z 300 = true) := by
    simpa [neg6, unit301] using c742
  have unit244 : (z 244 = true) := by
    simpa [unit302, unit301, unit300] using c795
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit246] using c834
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit302, unit244, unit246] using c838
  have unit189 : (z 189 = true) := by
    simpa [unit247, unit246, unit245] using c887
  simpa [unit188, unit189, unit246, unit190] using c881

theorem derive57_2913 (z : ℕ → Bool)
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c638 : (z 298 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit241 : (z 241 = true) := by
    simpa [neg2, neg0] using c634
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg1, neg2, neg0] using c638
  have unit183 : (z 183 = true) := by
    simpa [neg3, neg2, unit241] using c586
  have unit182 : (z 182 = true) := by
    simpa [neg4, unit183] using c526
  simpa [unit184, unit183, neg2, unit182] using c582

theorem derive57_2914 (z : ℕ → Bool)
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    : ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 240 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit184 : (z 184 = true) := by
    simpa [neg1, neg0, neg2] using c637
  have unit183 : (z 183 = true) := by
    simpa [neg3, neg2, neg0] using c586
  have unit182 : (z 182 = true) := by
    simpa [unit183, neg2, unit184] using c581
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg3, neg4, unit183] using c530
  have unit124 : (z 124 = true) := by
    simpa [neg5, neg4, unit182] using c478
  have unit123 : (z 123 = true) := by
    simpa [neg6, unit124] using c418
  simpa [unit125, unit124, neg4, unit123] using c474

theorem derive57_2915 (z : ℕ → Bool)
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    : ¬ (z 245 = true) ∨ ¬ (z 243 = true) ∨ (z 183 = true) ∨ (z 301 = true) ∨ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg3, neg1, neg0] using c788
  have unit244 : (z 244 = true) := by
    simpa [neg1, neg0] using c784
  have unit186 : (z 186 = true) := by
    simpa [neg4, neg1, unit244] using c736
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, neg1] using c732
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c676
  simpa [unit184, neg2, unit185] using c625

theorem derive57_2916 (z : ℕ → Bool)
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c422 : (z 180 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c370 : (z 65 = true) ∨ (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 123 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true))
    : ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) ∨ ¬ (z 63 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit125 : (z 125 = true) := by
    simpa [neg1, neg0, neg2] using c529
  have unit124 : (z 124 = true) := by
    simpa [neg3, neg2, neg0] using c478
  have unit123 : (z 123 = true) := by
    simpa [unit124, neg2, unit125] using c473
  have unit66 : ¬ (z 66 = true) := by
    simpa [neg3, neg4, unit124] using c422
  have unit65 : (z 65 = true) := by
    simpa [neg5, neg4, unit123] using c370
  have unit64 : (z 64 = true) := by
    simpa [neg6, unit65] using c310
  simpa [unit66, unit65, neg4, unit64] using c366

theorem derive57_2917 (z : ℕ → Bool)
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c680 : (z 242 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit185 : (z 185 = true) := by
    simpa [neg2, neg0] using c676
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg4, neg2, neg0] using c680
  have unit127 : (z 127 = true) := by
    simpa [neg3, neg2, unit185] using c628
  simpa [unit128, unit127, neg2, neg1] using c624

theorem derive57_2919 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, neg4] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg0] using c1091
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg2, unit310, unit311] using c1294
  simpa [unit312, unit311, neg3] using c1342

theorem derive57_2920 (z : ℕ → Bool)
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    : ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 195 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg1, neg0] using c1234
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg2, neg1, neg0] using c1187
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, neg0] using c1134
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c1083
  have unit306 : (z 306 = true) := by
    simpa [unit251, unit254, neg3, neg4] using c2919
  have unit248 : (z 248 = true) := by
    simpa [neg5, neg4, unit306] using c994
  simpa [unit250, unit249, unit306, unit248] using c1040

theorem derive57_2922 (z : ℕ → Bool)
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg0, neg1] using c934
  simpa [unit246, neg2, neg0] using c883

theorem derive57_2923 (z : ℕ → Bool)
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c2917 : ¬ (z 186 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 242 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit185 : (z 185 = true) := by
    simpa [neg1, neg0] using c676
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c2917
  have unit127 : (z 127 = true) := by
    simpa [neg3, neg1, unit185] using c628
  have unit125 : (z 125 = true) := by
    simpa [neg2, unit126] using c517
  simpa [unit126, unit125, unit127] using c568

theorem derive57_2924 (z : ℕ → Bool)
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    : ¬ (z 127 = true) ∨ (z 65 = true) ∨ ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 183 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg4, neg2, neg0] using c572
  have unit126 : (z 126 = true) := by
    simpa [neg2, neg0] using c568
  have unit68 : (z 68 = true) := by
    simpa [neg3, neg2, unit126] using c520
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit69, unit68, neg2] using c516
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit67, unit68] using c460
  simpa [unit66, neg1, unit67] using c409

theorem derive57_2925 (z : ℕ → Bool)
    (c2922 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 304 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg4] using c2922
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg3, neg2, neg0] using c938
  have unit189 : (z 189 = true) := by
    simpa [neg4, neg2, unit247] using c886
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit190, unit189, neg2] using c882
  simpa [unit188, neg1, unit189] using c826

theorem derive57_2926 (z : ℕ → Bool)
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c830 : (z 245 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    : ¬ (z 247 = true) ∨ ¬ (z 129 = true) ∨ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit189 : (z 189 = true) := by
    simpa [neg6, neg4, neg0] using c886
  have unit190 : (z 190 = true) := by
    simpa [neg2, neg0, neg4] using c937
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg4, unit190] using c881
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg6, neg3, unit189] using c830
  have unit130 : (z 130 = true) := by
    simpa [neg5, neg3, unit188] using c778
  simpa [unit131, unit130, neg3, neg1] using c774

theorem derive57_2927 (z : ℕ → Bool)
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true))
    : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit250 : (z 250 = true) := by
    simpa [neg2, neg0] using c1084
  simpa [neg1, neg0, neg3, unit250] using c1140

theorem derive57_2928 (z : ℕ → Bool)
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    : (z 252 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 190 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, neg4, neg5] using c2927
  have unit250 : (z 250 = true) := by
    simpa [unit251, neg0] using c1133
  have unit193 : (z 193 = true) := by
    simpa [unit251, unit250, neg4] using c1087
  have unit192 : (z 192 = true) := by
    simpa [neg6, neg4, unit250] using c1036
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg4, unit193] using c1031
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg6, neg2, unit192] using c980
  have unit133 : (z 133 = true) := by
    simpa [neg3, neg2, unit191] using c928
  simpa [unit134, unit133, neg2, neg1] using c924

theorem derive57_2929 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    : (z 251 = true) ∨ ¬ (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, neg5] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg2] using c1091
  have unit254 : (z 254 = true) := by
    simpa [neg2, neg0, neg4, neg5] using c2919
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, unit307, unit308] using c1144
  have unit310 : (z 310 = true) := by
    simpa [neg3, neg1, unit254] using c1238
  simpa [unit309, unit308, unit310] using c1192

theorem derive57_2930 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c2929 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    : ¬ (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 306 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, neg6] using c1042
  have unit194 : (z 194 = true) := by
    simpa [neg3, neg0, neg4] using c1181
  have unit251 : (z 251 = true) := by
    simpa [neg0, neg2, neg4, neg5, neg6] using c2929
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit307, neg1, unit251] using c1088
  simpa [unit193, unit194, unit251, neg3] using c1131

theorem derive57_2933 (z : ℕ → Bool)
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c2924 : ¬ (z 127 = true) ∨ (z 65 = true) ∨ ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 183 = true))
    (c369 : (z 179 = true) ∨ (z 121 = true) ∨ (z 123 = true) ∨ ¬ (z 65 = true))
    : ¬ (z 125 = true) ∨ ¬ (z 127 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 179 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg2, neg0] using c468
  have unit65 : (z 65 = true) := by
    simpa [neg1, neg0, neg2, neg3] using c2924
  simpa [neg4, neg5, unit123, unit65] using c369

theorem derive57_2935 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    : (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg1, neg5] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg1] using c1091
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, neg2, unit308] using c2927
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit251] using c1183
  have unit254 : (z 254 = true) := by
    simpa [neg1, unit251, neg4, neg5] using c2919
  simpa [neg3, neg0, unit253, unit254] using c1236

theorem derive57_2936 (z : ℕ → Bool)
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c2933 : ¬ (z 125 = true) ∨ ¬ (z 127 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c570 : (z 69 = true) ∨ (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 127 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c370 : (z 65 = true) ∨ (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 123 = true))
    (c421 : (z 66 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c416 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 65 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c566 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 68 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true))
    (c772 : (z 187 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c2935 : (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    : ¬ (z 127 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit185 : (z 185 = true) := by
    simpa [neg12, neg11, neg0] using c627
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg0, neg7, neg11, neg13, neg15] using c2933
  have unit128 : (z 128 = true) := by
    simpa [neg5, unit185, neg6] using c679
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg5, unit185] using c726
  have unit126 : (z 126 = true) := by
    simpa [unit125, neg7] using c517
  have unit123 : (z 123 = true) := by
    simpa [neg7, unit125] using c467
  have unit69 : (z 69 = true) := by
    simpa [unit125, unit126, neg0] using c570
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, neg0] using c674
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg5] using c775
  have unit65 : (z 65 = true) := by
    simpa [neg15, neg14, unit123] using c370
  have unit66 : (z 66 = true) := by
    simpa [neg7, unit123, neg14] using c421
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit123, unit65] using c416
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit69] using c510
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit126, unit68] using c566
  have unit71 : (z 71 = true) := by
    simpa [unit70, neg0, unit69] using c616
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit128, unit70] using c666
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit129, unit71] using c716
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit187, unit73, unit129] using c772
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit131, unit187, unit188] using c828
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit189, neg10, neg4] using c886
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, neg4] using c934
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, neg9, neg8] using c994
  have unit252 : (z 252 = true) := by
    simpa [unit306, unit249, neg2, neg3, neg8] using c2935
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg2, neg1, unit252] using c1182
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, neg1] using c1126
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit249, unit191] using c1032
  simpa [unit193, unit192, unit194] using c1075

theorem derive57_2937 (z : ℕ → Bool)
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2935 : (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    : ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) ∨ (z 303 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg2, neg0] using c984
  have unit252 : (z 252 = true) := by
    simpa [neg1, neg0, neg4, neg5, neg6] using c2935
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg7, neg8, unit247] using c885
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg4, neg3, unit252] using c1182
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, neg3] using c1126
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1075
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, neg0] using c1032
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c976
  simpa [unit190, unit189, unit191] using c925

theorem derive57_2938 (z : ℕ → Bool)
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2936 : ¬ (z 127 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c2925 : ¬ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c2937 : ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) ∨ (z 303 = true) ∨ (z 245 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2926 : ¬ (z 247 = true) ∨ ¬ (z 129 = true) ∨ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    : ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit305 : (z 305 = true) := by
    simpa [neg7, neg8] using c941
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, unit305, neg7, neg9, neg10, neg11, neg12, neg13, neg14] using c2936
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit127, neg10, neg5] using c628
  have unit187 : (z 187 = true) := by
    simpa [neg4, unit185] using c725
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit187, neg3, neg7, neg9] using c2925
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, neg7, unit305] using c994
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit306, unit248, neg0, neg1, neg2, unit305, neg8, neg9] using c2937
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c983
  have unit189 : (z 189 = true) := by
    simpa [neg9, neg3, unit247] using c886
  have unit190 : (z 190 = true) := by
    simpa [unit248, unit247, neg3] using c937
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit247, unit248, unit187, neg3, neg4, neg9] using c2926
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg3, unit190] using c881
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit129] using c667
  have unit130 : (z 130 = true) := by
    simpa [neg4, unit187, unit188] using c778
  simpa [unit129, unit128, unit130] using c718

theorem derive57_2939 (z : ℕ → Bool)
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c2926 : ¬ (z 247 = true) ∨ ¬ (z 129 = true) ∨ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    : ¬ (z 187 = true) ∨ ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit190 : (z 190 = true) := by
    simpa [neg2, neg1, neg3] using c937
  have unit189 : (z 189 = true) := by
    simpa [neg5, neg3, neg1] using c886
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg3, unit190] using c881
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg4, neg0] using c726
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg1, neg2, neg0, neg3, neg4, neg5] using c2926
  have unit130 : (z 130 = true) := by
    simpa [neg4, neg0, unit188] using c778
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg7, neg6, unit185] using c627
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit129] using c667
  simpa [unit129, unit128, unit130] using c718

theorem derive57_2940 (z : ℕ → Bool)
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c2939 : ¬ (z 187 = true) ∨ ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c2933 : ¬ (z 125 = true) ∨ ¬ (z 127 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    (c570 : (z 69 = true) ∨ (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 127 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c772 : (z 187 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit189 : (z 189 = true) := by
    simpa [neg6, neg2, neg0] using c886
  have unit190 : (z 190 = true) := by
    simpa [neg1, neg0, neg2] using c937
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg2, unit190] using c881
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg6, neg7, neg8] using c2939
  have unit185 : (z 185 = true) := by
    simpa [neg3, unit187] using c725
  have unit131 : (z 131 = true) := by
    simpa [unit187, unit188, unit189] using c828
  have unit127 : (z 127 = true) := by
    simpa [neg7, neg4, unit185] using c628
  have unit128 : (z 128 = true) := by
    simpa [neg3, unit185, neg4] using c679
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit127, neg5, neg7, neg9, neg10] using c2933
  have unit126 : (z 126 = true) := by
    simpa [unit127, neg4, unit128] using c623
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit185, unit127] using c674
  have unit69 : (z 69 = true) := by
    simpa [unit125, unit126, unit127] using c570
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit131] using c768
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit187, unit129, unit131] using c772
  have unit72 : ¬ (z 72 = true) := by
    simpa [neg3, unit128, unit130] using c722
  have unit71 : (z 71 = true) := by
    simpa [unit72, unit73] using c709
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit72, unit71, unit128] using c666
  simpa [unit70, unit69, unit71] using c610

theorem derive57_2941 (z : ℕ → Bool)
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c2940 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2935 : (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c2920 : ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 195 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    : (z 248 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit194 : (z 194 = true) := by
    simpa [neg1, neg2] using c1175
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg0, neg9, neg8] using c994
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, neg8] using c1042
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, neg4, neg5, neg6, neg7, neg10, neg11, neg12, neg13, neg14] using c2940
  have unit249 : (z 249 = true) := by
    simpa [neg0, unit247] using c983
  have unit252 : (z 252 = true) := by
    simpa [unit306, unit249, neg2, neg3, neg8] using c2935
  have unit253 : (z 253 = true) := by
    simpa [unit252, neg1, neg3, neg8, neg9] using c2920
  have unit251 : (z 251 = true) := by
    simpa [neg1, unit252, unit253] using c1186
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit251] using c1084
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit307, unit249, unit251] using c1088
  have unit192 : (z 192 = true) := by
    simpa [neg0, unit249, unit250] using c1036
  simpa [unit193, unit192, unit194] using c1076

theorem derive57_2942 (z : ℕ → Bool)
    (c2922 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2925 : ¬ (z 248 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 246 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg4] using c2922
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg3, neg1, neg0] using c938
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c2925
  have unit189 : (z 189 = true) := by
    simpa [neg4, neg1, unit247] using c886
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg2] using c775
  simpa [unit190, unit189, neg1, unit188] using c882

theorem derive57_2943 (z : ℕ → Bool)
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2938 : ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true))
    (c2941 : (z 248 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ ¬ (z 305 = true) ∨ (z 304 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    : (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg2, neg3, neg6, neg8] using c2942
  have unit305 : (z 305 = true) := by
    simpa [neg6, neg7] using c941
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2938
  simpa [unit248, unit195, neg0, neg1, neg2, neg3, neg4, neg5, unit305, neg6, neg8, neg9, neg10, neg11, neg13] using c2941

theorem derive57_2944 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2929 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 305 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg4, neg6] using c1042
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg0, neg1] using c1176
  have unit193 : (z 193 = true) := by
    simpa [unit194, neg0] using c1125
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, neg3] using c1088
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, neg4, neg1, neg2, neg6] using c2929
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c1133
  have unit192 : (z 192 = true) := by
    simpa [neg5, neg3, unit250] using c1036
  simpa [unit194, unit193, unit250, unit192] using c1082

theorem derive57_2945 (z : ℕ → Bool)
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2942 : ¬ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ (z 304 = true) ∨ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2940 : ¬ (z 247 = true) ∨ (z 248 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ (z 121 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2943 : (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 246 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true))
    (c2944 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 305 = true))
    (c2930 : ¬ (z 252 = true) ∨ ¬ (z 249 = true) ∨ (z 306 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    : ¬ (z 313 = true) ∨ (z 244 = true) ∨ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 304 = true) ∨ (z 303 = true) ∨ (z 245 = true) ∨ (z 183 = true) ∨ (z 241 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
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
    simpa [unit248, unit246, neg2, neg3, neg4, neg7, neg8, neg9, neg10, neg12] using c2940
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg6, neg7, unit247] using c885
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit196 : (z 196 = true) := by
    simpa [neg0, unit246, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c2943
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg0, unit249, unit306, unit248, unit305] using c2944
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit249, unit306, unit195, unit196, neg0, unit305] using c2930
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit249, unit308] using c2927
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c1133
  have unit193 : (z 193 = true) := by
    simpa [unit251, unit250, unit249] using c1087
  have unit192 : (z 192 = true) := by
    simpa [unit248, unit249, unit250] using c1036
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit195] using c1126
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit251, unit193, unit195] using c1130
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit249, unit193] using c1031
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit252, unit194, unit196] using c1180
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1117
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, unit193] using c1074
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1018
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c967
  have unit190 : (z 190 = true) := by
    simpa [unit134, unit191, unit192] using c978
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit134, unit133, unit190] using c924
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c876
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c868
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg1, neg2, unit188] using c777
  simpa [unit131, unit130, unit132] using c817

theorem derive57_2946 (z : ℕ → Bool)
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    : (z 252 = true) ∨ ¬ (z 196 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, neg4, neg3] using c2927
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit251] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, neg5, neg3] using c1144
  have unit311 : (z 311 = true) := by
    simpa [neg6, unit309, unit253] using c1243
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, neg3] using c1192
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg2, neg8, unit311] using c1348
  have unit254 : (z 254 = true) := by
    simpa [unit310, neg0, neg1] using c1235
  simpa [neg7, unit310, unit312, unit254] using c1293

theorem derive57_2947 (z : ℕ → Bool)
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c927 : (z 247 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 133 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    : ¬ (z 193 = true) ∨ (z 192 = true) ∨ (z 251 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ (z 189 = true) ∨ (z 247 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg2, neg0, neg4] using c1130
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg1, neg0] using c1026
  have unit136 : (z 136 = true) := by
    simpa [neg1, neg0, neg3] using c1078
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg6, neg5, unit191] using c927
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, neg0] using c1074
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit135] using c967
  simpa [unit135, unit134, unit136] using c1018

theorem derive57_2949 (z : ℕ → Bool)
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    (c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true))
    : ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 264 = true) ∨ (z 265 = true) ∨ ¬ (z 208 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit263 : (z 263 = true) := by
    simpa [neg0, neg2] using c1734
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg1, neg0, neg2] using c1738
  have unit207 : (z 207 = true) := by
    simpa [neg3, neg2, unit263] using c1787
  simpa [unit206, unit207, neg2, neg4] using c1781

theorem derive57_2950 (z : ℕ → Bool)
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c2947 : ¬ (z 193 = true) ∨ (z 192 = true) ∨ (z 251 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ (z 189 = true) ∨ (z 247 = true))
    (c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    : (z 251 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit194 : (z 194 = true) := by
    simpa [neg1, neg2, neg3] using c1181
  have unit308 : (z 308 = true) := by
    simpa [neg7, neg9] using c1091
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg7, unit308] using c1144
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg0, neg2] using c1134
  have unit253 : (z 253 = true) := by
    simpa [unit309, neg0, neg1] using c1185
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg9, neg10, unit250] using c1035
  have unit197 : (z 197 = true) := by
    simpa [neg3, unit253, neg1] using c1232
  have unit311 : (z 311 = true) := by
    simpa [neg11, unit309, unit253] using c1243
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, neg3, neg2] using c1238
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit254, unit310, unit311] using c1294
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit314 : (z 314 = true) := by
    simpa [neg5, unit312] using c1391
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, neg0, unit194, neg1, neg6, neg8] using c2947
  have unit137 : (z 137 = true) := by
    simpa [unit193, unit194, neg1] using c1128
  have unit315 : (z 315 = true) := by
    simpa [unit314, neg4] using c1492
  have unit257 : (z 257 = true) := by
    simpa [neg5, unit314, unit315] using c1444
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit256, unit257] using c1386
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c1326
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit255, unit197, unit199] using c1330
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit254, neg3, unit198] using c1280
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1267
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit139] using c1168
  simpa [unit140, unit139, neg3, unit138] using c1224

theorem derive57_2951 (z : ℕ → Bool)
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c2950 : (z 251 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    : ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit249 : (z 249 = true) := by
    simpa [neg9, neg7] using c983
  have unit194 : (z 194 = true) := by
    simpa [neg0, neg1, neg2] using c1181
  have unit251 : (z 251 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10] using c2950
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg6, unit249, unit251] using c1088
  simpa [unit193, unit194, unit251, neg0] using c1131

theorem derive57_2952 (z : ℕ → Bool)
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2946 : (z 252 = true) ∨ ¬ (z 196 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2951 : ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    : ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit308 : (z 308 = true) := by
    simpa [neg5, neg7] using c1091
  have unit249 : (z 249 = true) := by
    simpa [neg8, neg6] using c983
  have unit252 : (z 252 = true) := by
    simpa [neg0, neg3, unit308, unit249, neg5, neg9, neg10, neg11] using c2946
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit252, neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9] using c2951
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, neg0] using c1176
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c1125
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg5, unit193, unit249] using c1088
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, neg5, unit308] using c1144
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg3, neg11, unit311] using c1348
  have unit314 : (z 314 = true) := by
    simpa [neg3, unit312] using c1391
  have unit315 : (z 315 = true) := by
    simpa [unit314, neg1] using c1492
  have unit259 : (z 259 = true) := by
    simpa [neg2, neg1, unit315] using c1545
  have unit257 : (z 257 = true) := by
    simpa [neg3, unit314, unit315] using c1444
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit259] using c1484
  have unit256 : (z 256 = true) := by
    simpa [unit257, unit314, unit258] using c1439
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg3, unit255, unit257] using c1388
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit255, unit256] using c1336
  have unit197 : (z 197 = true) := by
    simpa [neg0, unit198] using c1276
  simpa [unit199, unit198, unit255, unit197] using c1332

theorem derive57_2953 (z : ℕ → Bool)
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1332 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 197 = true))
    : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg5, neg0, neg3] using c1388
  have unit198 : (z 198 = true) := by
    simpa [neg4, neg0, neg2] using c1336
  simpa [unit199, unit198, neg0, neg1] using c1332

theorem derive57_2954 (z : ℕ → Bool)
    (c1129 : (z 137 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 193 = true) ∨ (z 138 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) ∨ (z 195 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit137 : (z 137 = true) := by
    simpa [neg4, neg3, neg0] using c1129
  have unit191 : (z 191 = true) := by
    simpa [neg2, neg6, neg0] using c1031
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg1, unit137, neg3] using c1124
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1068
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1017
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit135, unit134, unit191] using c974
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg7, unit134, neg2] using c980
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit133, unit134] using c918
  have unit188 : (z 188 = true) := by
    simpa [neg5, unit190] using c875
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit133] using c867
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit132, unit131, unit188] using c824
  have unit187 : (z 187 = true) := by
    simpa [neg9, neg5, unit131] using c827
  simpa [unit130, neg8, unit187, unit188] using c778

theorem derive57_2955 (z : ℕ → Bool)
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2953 : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c2954 : ¬ (z 193 = true) ∨ (z 138 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) ∨ (z 195 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit194 : (z 194 = true) := by
    simpa [neg0, neg5] using c1175
  have unit197 : (z 197 = true) := by
    simpa [neg5, neg0] using c1225
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, neg1, neg2, neg3, neg6] using c2953
  have unit253 : (z 253 = true) := by
    simpa [neg3, unit255] using c1283
  have unit199 : (z 199 = true) := by
    simpa [unit255, neg1, neg2] using c1386
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg5, neg3, unit253] using c1237
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit199] using c1326
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit255, unit197, unit199] using c1330
  have unit250 : (z 250 = true) := by
    simpa [neg4, unit252] using c1133
  have unit140 : (z 140 = true) := by
    simpa [neg5, unit197, unit198] using c1278
  have unit192 : (z 192 = true) := by
    simpa [neg9, neg8, unit250] using c1036
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit197] using c1274
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1218
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit138, unit192, unit194, neg0, neg7, neg8, neg9, neg10, neg11] using c2954
  simpa [unit193, neg4, unit250, neg8] using c1087

theorem derive57_2956 (z : ℕ → Bool)
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c2955 : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c928 : (z 133 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    : (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg8, neg5] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, neg5] using c1192
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg4, neg13, unit311] using c1348
  have unit314 : (z 314 = true) := by
    simpa [neg4, unit312] using c1391
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg12, unit310, unit312] using c1293
  have unit315 : (z 315 = true) := by
    simpa [unit314, neg2] using c1492
  have unit259 : (z 259 = true) := by
    simpa [neg3, neg2, unit315] using c1545
  have unit257 : (z 257 = true) := by
    simpa [neg4, unit314, unit315] using c1444
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit259] using c1484
  have unit256 : (z 256 = true) := by
    simpa [unit257, unit314, unit258] using c1439
  have unit195 : (z 195 = true) := by
    simpa [unit256, unit257, unit254, neg0, neg1, neg4, neg6, neg7, neg9, neg10, neg11] using c2955
  have unit253 : (z 253 = true) := by
    simpa [unit309, neg0, unit195] using c1185
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1, unit254, unit253] using c1237
  have unit250 : (z 250 = true) := by
    simpa [neg0, unit252] using c1133
  have unit192 : (z 192 = true) := by
    simpa [neg9, neg7, unit250] using c1036
  have unit193 : (z 193 = true) := by
    simpa [neg0, unit250, neg7] using c1087
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg7, unit193] using c1031
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, unit193, unit195] using c1130
  have unit138 : (z 138 = true) := by
    simpa [neg1, unit195, unit194] using c1179
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1118
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1067
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit192] using c1024
  have unit190 : (z 190 = true) := by
    simpa [unit134, unit191, unit192] using c978
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c968
  simpa [unit133, neg6, unit190, unit191] using c928

theorem derive57_2958 (z : ℕ → Bool)
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg0, neg1] using c976
  simpa [unit190, neg2, neg0] using c925

theorem derive57_2960 (z : ℕ → Bool)
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1888 : (z 323 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true))
    : ¬ (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 267 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg2] using c1884
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg1, neg0, neg2] using c1888
  have unit210 : (z 210 = true) := by
    simpa [neg3, neg2, unit266] using c1937
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg4] using c1976
  simpa [unit209, unit210, neg2, unit211] using c1931

theorem derive57_2961 (z : ℕ → Bool)
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2029 : (z 155 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    : ¬ (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 156 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg2] using c1976
  have unit154 : ¬ (z 154 = true) := by
    simpa [neg1, neg0, neg2] using c1980
  have unit155 : (z 155 = true) := by
    simpa [neg3, neg2, unit211] using c2029
  simpa [unit154, unit155, neg2, neg4] using c2023

theorem derive57_2964 (z : ℕ → Bool)
    (c2949 : ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 264 = true) ∨ (z 265 = true) ∨ ¬ (z 208 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 262 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 264 = true) ∨ (z 320 = true) ∨ (z 265 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg3, neg2, neg4] using c2949
  have unit263 : (z 263 = true) := by
    simpa [neg0, neg2] using c1734
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, neg1] using c1826
  simpa [unit207, neg4, neg2, unit263] using c1787

theorem derive57_2965 (z : ℕ → Bool)
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c2956 : (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    : (z 318 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 319 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg0, neg3] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, neg0] using c1591
  simpa [neg1, neg2, unit316, unit317, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2956

theorem derive57_2966 (z : ℕ → Bool)
    (c2949 : ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 264 = true) ∨ (z 265 = true) ∨ ¬ (z 208 = true))
    (c2964 : ¬ (z 262 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 264 = true) ∨ (z 320 = true) ∨ (z 265 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    : ¬ (z 262 = true) ∨ ¬ (z 264 = true) ∨ (z 210 = true) ∨ (z 320 = true) ∨ (z 265 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg3, neg1, neg4] using c2949
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c2964
  simpa [unit209, unit208, neg2] using c1875

theorem derive57_2968 (z : ℕ → Bool)
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2609 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg0, neg1] using c2660
  simpa [unit110, neg2, neg0] using c2609

theorem derive57_2969 (z : ℕ → Bool)
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    : ¬ (z 251 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit250 : (z 250 = true) := by
    simpa [neg2, neg0] using c1084
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg3, neg2, neg0] using c1088
  have unit192 : (z 192 = true) := by
    simpa [neg4, neg2, unit250] using c1036
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, neg2] using c1032
  simpa [unit191, unit192, neg1] using c2958

theorem derive57_2971 (z : ℕ → Bool)
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1631 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 205 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1478 : (z 144 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c1428 : (z 143 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    : (z 210 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 263 = true) ∨ (z 199 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg2, neg1] using c1834
  have unit206 : (z 206 = true) := by
    simpa [unit264, neg7, neg10] using c1737
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg0, neg4, neg1] using c1937
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg3, neg2, unit267] using c1885
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg0] using c1875
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c1776
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit264, unit206, unit208] using c1780
  have unit151 : (z 151 = true) := by
    simpa [unit209, unit208, unit207] using c1829
  have unit205 : (z 205 = true) := by
    simpa [unit206, neg7, unit207] using c1731
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c1768
  have unit204 : (z 204 = true) := by
    simpa [unit205, neg10, unit206] using c1681
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c1717
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit205] using c1674
  have unit203 : (z 203 = true) := by
    simpa [unit204, neg9, unit205] using c1631
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c1618
  have unit201 : (z 201 = true) := by
    simpa [neg5, neg6, unit203] using c1531
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c1567
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, neg5] using c1524
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c1468
  have unit200 : (z 200 = true) := by
    simpa [unit144, unit201, neg5] using c1478
  simpa [unit143, neg8, unit200, unit201] using c1428

theorem derive57_2972 (z : ℕ → Bool)
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c2179 : (z 158 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    : (z 267 = true) ∨ ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 216 = true) ∨ (z 323 = true) ∨ ¬ (z 270 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit154 : ¬ (z 154 = true) := by
    simpa [neg6, neg1, neg7] using c1980
  have unit211 : (z 211 = true) := by
    simpa [neg1, neg7] using c1976
  have unit269 : (z 269 = true) := by
    simpa [neg6, neg0] using c1983
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg4, neg2, neg0] using c1885
  have unit213 : (z 213 = true) := by
    simpa [neg8, neg5, unit269] using c2087
  have unit153 : (z 153 = true) := by
    simpa [unit209, neg1, unit211] using c1928
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg5, neg7] using c2082
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, unit153] using c1968
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c2017
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit213] using c2073
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c2118
  have unit215 : (z 215 = true) := by
    simpa [unit157, unit214, unit213] using c2129
  simpa [unit158, neg3, unit215, unit214] using c2179

theorem derive57_2976 (z : ℕ → Bool)
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2329 : (z 161 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    : ¬ (z 216 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 274 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg2] using c2276
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg4, neg0, neg2] using c2280
  have unit161 : (z 161 = true) := by
    simpa [neg3, neg2, unit217] using c2329
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, neg2] using c2323
  simpa [unit162, unit161, neg1] using c2368

theorem derive57_2978 (z : ℕ → Bool)
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1817 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2961 : ¬ (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2177 : (z 272 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 158 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    : ¬ (z 267 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 268 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 327 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg3, neg2] using c1834
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg4, neg0] using c1984
  have unit210 : (z 210 = true) := by
    simpa [neg4, neg0, neg2] using c1937
  have unit209 : (z 209 = true) := by
    simpa [neg3, neg2, neg0] using c1886
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg8, unit269, neg7] using c2085
  have unit208 : (z 208 = true) := by
    simpa [unit209, neg2, unit210] using c1881
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg0, unit209] using c1932
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit208] using c1776
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit264, neg1, unit208] using c1780
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg3, unit207, unit209] using c1830
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit150] using c1817
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit151, unit152, unit209] using c1873
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit153, unit152] using c1918
  have unit212 : (z 212 = true) := by
    simpa [unit154, unit211, unit210] using c1979
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit153] using c1967
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c2076
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit210, neg4, unit212, unit213] using c2961
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c2068
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg5, unit214, neg6] using c2177
  simpa [unit157, unit156, unit158] using c2117

theorem derive57_2979 (z : ℕ → Bool)
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c2978 : ¬ (z 267 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 268 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2972 : (z 267 = true) ∨ ¬ (z 210 = true) ∨ (z 265 = true) ∨ (z 216 = true) ∨ (z 323 = true) ∨ ¬ (z 270 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 271 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1978 : (z 154 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2329 : (z 161 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    : ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 327 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit270 : (z 270 = true) := by
    simpa [neg9, neg5] using c2133
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg1, neg0] using c1834
  have unit263 : (z 263 = true) := by
    simpa [unit264, neg1] using c1783
  have unit206 : (z 206 = true) := by
    simpa [unit264, unit263, neg4] using c1737
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit206, neg0, neg1, neg3, neg5, neg6, neg9, neg10] using c2978
  have unit269 : (z 269 = true) := by
    simpa [neg3, unit267] using c1983
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, neg1, unit267] using c1885
  have unit212 : (z 212 = true) := by
    simpa [neg3, unit269, unit270] using c2036
  have unit213 : (z 213 = true) := by
    simpa [neg9, unit270, unit269] using c2087
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit267, neg1, neg6, neg2, unit270, neg3, unit212, neg9] using c2972
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit270, unit212] using c2082
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit154 : (z 154 = true) := by
    simpa [unit210, unit211, unit212] using c1978
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c1776
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit264, unit206, unit208] using c1780
  have unit151 : (z 151 = true) := by
    simpa [unit209, unit208, unit207] using c1829
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit150, unit151, unit208] using c1823
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit152, unit151] using c1868
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit153, unit154, unit211] using c1973
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c2018
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c2067
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, unit214] using c2123
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg9, unit157, unit213] using c2130
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c2168
  have unit217 : (z 217 = true) := by
    simpa [neg6, unit215] using c2225
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c2217
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit217] using c2273
  simpa [unit161, neg8, neg7, unit217] using c2329

theorem derive57_2980 (z : ℕ → Bool)
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c2979 : ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2966 : ¬ (z 262 = true) ∨ ¬ (z 264 = true) ∨ (z 210 = true) ∨ (z 320 = true) ∨ (z 265 = true))
    : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit325 : (z 325 = true) := by
    simpa [neg9, neg10] using c2041
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg0, neg9, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg11, neg3, unit323] using c1843
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit323, neg0, neg1, neg4, neg5, neg6, neg7, neg8, neg10] using c2979
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit324, unit266, neg0] using c1935
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c1833
  simpa [neg1, unit264, unit210, neg2, unit265] using c2966

theorem derive57_2981 (z : ℕ → Bool)
    (c1993 : (z 343 = true) ∨ (z 324 = true) ∨ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1989 : (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 269 = true))
    (c1939 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 268 = true))
    : ¬ (z 268 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 325 = true) ∨ (z 326 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit324 : (z 324 = true) := by
    simpa [neg5, neg4, neg0] using c1993
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg2] using c2034
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg6, neg1, unit324] using c1896
  have unit267 : (z 267 = true) := by
    simpa [neg0, neg3, unit269] using c1989
  simpa [unit266, unit267, unit324, neg0] using c1939

theorem derive57_2982 (z : ℕ → Bool)
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2969 : ¬ (z 251 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c2965 : (z 318 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 319 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c2952 : ¬ (z 196 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    : (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit249 : (z 249 = true) := by
    simpa [neg6, neg4] using c983
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg2, unit249, neg3, neg6] using c2969
  have unit308 : (z 308 = true) := by
    simpa [neg3, neg5] using c1091
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg0, neg1] using c1642
  have unit196 : (z 196 = true) := by
    simpa [neg0, unit251, neg1, neg7, unit308, neg2, unit249, neg3, neg6, neg8, neg9, neg11, neg12] using c2965
  have unit316 : (z 316 = true) := by
    simpa [unit317, neg0] using c1591
  simpa [unit196, unit316, unit317, neg7, neg2, neg3, neg4, neg5, neg6, neg10, neg11, neg12] using c2952

theorem derive57_2983 (z : ℕ → Bool)
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1745 : (z 263 = true) ∨ (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 319 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1739 : (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 264 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1894 : (z 266 = true) ∨ (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 324 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1889 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 267 = true))
    : (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 325 = true) ∨ (z 326 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit320 : (z 320 = true) := by
    simpa [neg0, neg2, neg1] using c1695
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg3, unit320] using c1792
  have unit263 : (z 263 = true) := by
    simpa [neg3, unit320, neg2] using c1745
  have unit323 : (z 323 = true) := by
    simpa [unit322, neg3] using c1841
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, unit263, unit320] using c1739
  have unit324 : (z 324 = true) := by
    simpa [unit323, neg4] using c1942
  have unit266 : (z 266 = true) := by
    simpa [unit322, unit323, unit324] using c1894
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c1784
  have unit268 : (z 268 = true) := by
    simpa [neg5, neg4, unit324] using c1995
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit268] using c1934
  simpa [unit265, unit266, unit323, unit267] using c1889

theorem derive57_2984 (z : ℕ → Bool)
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2982 : (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c2983 : (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 319 = true) ∨ (z 321 = true) ∨ ¬ (z 325 = true) ∨ (z 326 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c2980 : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c2981 : ¬ (z 268 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 325 = true) ∨ (z 326 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    : ¬ (z 319 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit270 : (z 270 = true) := by
    simpa [neg14, neg2] using c2133
  have unit325 : (z 325 = true) := by
    simpa [neg15, neg16] using c2041
  have unit318 : (z 318 = true) := by
    simpa [neg0, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg17, neg18, neg19] using c2982
  have unit262 : (z 262 = true) := by
    simpa [unit318, neg0, neg1, unit325, neg15] using c2983
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg17, unit262, unit318] using c1696
  have unit268 : (z 268 = true) := by
    simpa [unit262, unit320, neg1, neg2, neg3, neg12, neg13, neg14, neg15, neg16, neg17] using c2980
  have unit322 : (z 322 = true) := by
    simpa [neg1, unit320] using c1791
  simpa [unit268, unit322, unit270, unit325, neg15, neg17, neg18] using c2981

theorem derive57_2985 (z : ℕ → Bool)
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg4, neg0, neg1] using c2038
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg1] using c2034
  have unit213 : (z 213 = true) := by
    simpa [neg3, neg1, unit269] using c2087
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, neg1] using c2081
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c2126
  simpa [unit215, unit214, neg2] using c2175

theorem derive57_2987 (z : ℕ → Bool)
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2179 : (z 158 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    : ¬ (z 269 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 215 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit212 : (z 212 = true) := by
    simpa [neg3, neg0, neg4] using c2036
  have unit213 : (z 213 = true) := by
    simpa [neg6, neg4, neg0] using c2087
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg4, unit212] using c2082
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg6, unit213, neg2] using c2130
  have unit158 : (z 158 = true) := by
    simpa [neg5, neg2, unit214] using c2179
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, neg2] using c2173
  simpa [unit159, unit158, neg1] using c2218

theorem derive57_2988 (z : ℕ → Bool)
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c2984 : ¬ (z 319 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    : (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit325 : (z 325 = true) := by
    simpa [neg14, neg15] using c2041
  have unit270 : (z 270 = true) := by
    simpa [neg13, neg1] using c2133
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, neg2, neg13, neg14] using c2985
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg14, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c2984
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg0, unit322] using c1792
  simpa [unit320, unit319, neg0] using c1741

theorem derive57_2989 (z : ℕ → Bool)
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1888 : (z 323 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2960 : ¬ (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 267 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    : (z 269 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg6, neg0, neg5] using c2085
  have unit267 : (z 267 = true) := by
    simpa [neg4, neg0] using c1983
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg3, neg2, unit267] using c1888
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg2, neg3, unit267, neg4] using c2960
  have unit210 : (z 210 = true) := by
    simpa [neg4, unit267, neg1] using c1937
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit267] using c1931
  simpa [unit212, unit211, unit213] using c2025

theorem derive57_2990 (z : ℕ → Bool)
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2987 : ¬ (z 269 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 215 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2179 : (z 158 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    : ¬ (z 269 = true) ∨ (z 161 = true) ∨ ¬ (z 215 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit212 : (z 212 = true) := by
    simpa [neg3, neg0, neg4] using c2036
  have unit213 : (z 213 = true) := by
    simpa [neg6, neg4, neg0] using c2087
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5, neg6] using c2987
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg4, unit212] using c2082
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg6, unit213, neg2] using c2130
  have unit159 : (z 159 = true) := by
    simpa [unit160, neg1] using c2267
  have unit158 : (z 158 = true) := by
    simpa [neg5, neg2, unit214] using c2179
  simpa [unit157, unit158, neg2, unit159] using c2173

theorem derive57_2992 (z : ℕ → Bool)
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c2989 : (z 269 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    : (z 269 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit267 : (z 267 = true) := by
    simpa [neg3, neg0] using c1983
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c2989
  simpa [unit266, neg1, unit267] using c1884

theorem derive57_2993 (z : ℕ → Bool)
    (c2992 : (z 269 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c2036 : (z 212 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2990 : ¬ (z 269 = true) ∨ (z 161 = true) ∨ ¬ (z 215 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true))
    (c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true))
    : ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 219 = true) ∨ (z 275 = true) ∨ (z 271 = true) ∨ (z 327 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg1, neg2, neg7, neg8] using c2992
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg2, unit269] using c1984
  have unit212 : (z 212 = true) := by
    simpa [neg2, unit269, neg3] using c2036
  have unit213 : (z 213 = true) := by
    simpa [neg7, neg3, unit269] using c2087
  have unit266 : (z 266 = true) := by
    simpa [unit267, neg2] using c1933
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit266, neg0] using c1887
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg3, unit212] using c2082
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit211] using c1926
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit267, unit209, unit211] using c1930
  have unit154 : ¬ (z 154 = true) := by
    simpa [neg2, unit210, unit212] using c1980
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit153] using c1967
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, unit212] using c2023
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c2068
  have unit215 : (z 215 = true) := by
    simpa [unit157, unit214, unit213] using c2129
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, unit215] using c2226
  have unit161 : (z 161 = true) := by
    simpa [unit269, unit215, neg2, neg3, neg4, neg7] using c2990
  simpa [neg6, unit217, neg5, unit161] using c2327

theorem derive57_2997 (z : ℕ → Bool)
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1497 : (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 316 = true))
    : (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit315 : (z 315 = true) := by
    simpa [neg0, neg1] using c1441
  simpa [neg0, unit315, neg3, neg2] using c1497

theorem derive57_2998 (z : ℕ → Bool)
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1197 : (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 310 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    : (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1] using c1141
  have unit310 : ¬ (z 310 = true) := by
    simpa [neg0, unit309, neg3] using c1197
  simpa [unit310, unit309, neg2] using c1242

theorem derive57_2999 (z : ℕ → Bool)
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    : ¬ (z 309 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 311 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg5, neg0, neg4] using c1246
  have unit251 : (z 251 = true) := by
    simpa [neg3, neg2, neg0] using c1144
  have unit252 : (z 252 = true) := by
    simpa [unit251, neg2, neg1] using c1140
  simpa [unit253, unit252, neg0, unit251] using c1190

theorem derive57_3000 (z : ℕ → Bool)
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    : (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg6, neg5] using c286
  have unit178 : (z 178 = true) := by
    simpa [neg0, neg1] using c325
  have unit237 : (z 237 = true) := by
    simpa [neg3, unit235] using c383
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg3, neg2, unit178] using c380
  simpa [unit180, neg3, unit237, neg4] using c436

theorem derive57_3001 (z : ℕ → Bool)
    (c3000 : (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    : (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit177 : (z 177 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg5, neg6] using c3000
  have unit176 : (z 176 = true) := by
    simpa [neg7, unit177] using c226
  have unit235 : (z 235 = true) := by
    simpa [neg4, neg6, unit177] using c285
  have unit178 : (z 178 = true) := by
    simpa [unit177, neg5, unit176] using c282
  simpa [neg0, unit178, unit235, unit177] using c332

theorem derive57_3002 (z : ℕ → Bool)
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    : ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ (z 183 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg4, neg2, neg0] using c380
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, neg1] using c426
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit180, neg4, neg5] using c436
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg6, unit181, neg7] using c527
  have unit235 : (z 235 = true) := by
    simpa [neg4, unit237] using c383
  have unit123 : (z 123 = true) := by
    simpa [neg3, unit125] using c467
  have unit177 : (z 177 = true) := by
    simpa [neg9, neg8, unit235] using c286
  have unit121 : (z 121 = true) := by
    simpa [neg2, neg1, unit123] using c373
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg9, neg10, unit177] using c230
  have unit120 : (z 120 = true) := by
    simpa [unit121, neg0, neg2] using c323
  simpa [unit119, unit120, unit177, unit121] using c273

theorem derive57_3003 (z : ℕ → Bool)
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg1, neg0, neg3] using c523
  have unit127 : (z 127 = true) := by
    simpa [unit126, neg2] using c617
  simpa [unit126, neg0, unit127] using c568

theorem derive57_3004 (z : ℕ → Bool)
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c3002 : ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ (z 183 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    : (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg0, neg4, neg5] using c3003
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit125, neg6, neg5] using c529
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, neg5] using c476
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit181, neg3, neg2] using c487
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c425
  have unit235 : (z 235 = true) := by
    simpa [neg1, unit237] using c383
  have unit178 : (z 178 = true) := by
    simpa [neg1, unit235, neg7] using c337
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit178, unit179, neg0, neg1, neg2, neg3, neg6, neg7, neg8, neg9] using c3002
  simpa [unit122, unit180, unit179, unit178] using c379

theorem derive57_3005 (z : ℕ → Bool)
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    : (z 181 = true) ∨ ¬ (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ ¬ (z 182 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit234 : (z 234 = true) := by
    simpa [neg6, neg7] using c233
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, neg5] using c476
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg0, neg4, neg3] using c487
  have unit179 : (z 179 = true) := by
    simpa [unit180, neg0] using c425
  have unit235 : (z 235 = true) := by
    simpa [neg2, unit237] using c383
  have unit178 : (z 178 = true) := by
    simpa [neg2, unit235, unit234] using c337
  have unit177 : (z 177 = true) := by
    simpa [neg6, unit234, unit235] using c286
  have unit122 : (z 122 = true) := by
    simpa [unit180, unit179, unit178] using c379
  have unit176 : (z 176 = true) := by
    simpa [neg8, unit177] using c226
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg6, neg8, unit177] using c230
  have unit123 : (z 123 = true) := by
    simpa [unit122, neg1] using c418
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg7, neg9, unit176] using c180
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit179, unit123] using c373
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c217
  simpa [unit119, unit120, unit177, unit121] using c273

theorem derive57_3006 (z : ℕ → Bool)
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c3004 : (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c3005 : (z 181 = true) ∨ ¬ (z 124 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 239 = true) ∨ ¬ (z 182 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    : (z 183 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit234 : (z 234 = true) := by
    simpa [neg8, neg9] using c233
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, neg3, neg5] using c631
  have unit182 : (z 182 = true) := by
    simpa [neg0, unit184] using c575
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit184, neg4, neg3] using c637
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg4, unit184, neg6] using c677
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, neg3] using c584
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c533
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, neg2, neg1] using c545
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg12, unit238, neg1] using c496
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg13, neg7, unit294] using c393
  have unit124 : (z 124 = true) := by
    simpa [unit236, unit238, unit239, unit128, unit182, neg0, unit234, neg8, neg10] using c3004
  have unit181 : (z 181 = true) := by
    simpa [unit124, unit236, unit238, unit239, unit182, neg8, neg9, neg10, neg11] using c3005
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit238, unit182] using c481
  have unit125 : (z 125 = true) := by
    simpa [neg0, unit182, unit181] using c529
  have unit237 : (z 237 = true) := by
    simpa [unit295, unit239, unit181] using c485
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit237, unit181] using c431
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit181, unit125] using c473
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit122 : (z 122 = true) := by
    simpa [unit123, unit180, unit124] using c423
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit179, unit123] using c373
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit235, unit121, unit179] using c330
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit236, unit122, unit180] using c380
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg9, neg11, unit176] using c180
  have unit119 : (z 119 = true) := by
    simpa [unit177, unit176, neg10] using c229
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit176] using c223
  simpa [unit120, unit119, unit121] using c268

theorem derive57_3007 (z : ℕ → Bool)
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c422 : (z 180 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    : ¬ (z 122 = true) ∨ (z 181 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit179 : (z 179 = true) := by
    simpa [neg5, neg1] using c425
  have unit178 : (z 178 = true) := by
    simpa [neg6, neg5, neg0] using c377
  have unit123 : (z 123 = true) := by
    simpa [neg0, neg3] using c418
  have unit66 : ¬ (z 66 = true) := by
    simpa [neg5, neg0, neg3] using c422
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg4, unit178] using c276
  have unit121 : (z 121 = true) := by
    simpa [neg4, unit178, unit179] using c328
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg1, unit123, neg2] using c472
  have unit118 : (z 118 = true) := by
    simpa [unit176, neg7, neg8] using c179
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit178, neg0] using c323
  have unit65 : (z 65 = true) := by
    simpa [unit66, unit67] using c409
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit176, unit118, unit120] using c222
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit66, unit65, neg0] using c366
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg4, unit119, unit121] using c272
  simpa [unit63, unit62, unit64] using c259

theorem derive57_3008 (z : ℕ → Bool)
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c3007 : ¬ (z 122 = true) ∨ (z 181 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    : ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 239 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg5, neg0, neg6] using c530
  have unit179 : (z 179 = true) := by
    simpa [neg3, unit181] using c425
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit181, neg0, neg1, neg2, neg3, neg4, neg8, neg9] using c3007
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit122, neg3, unit179] using c379
  have unit176 : (z 176 = true) := by
    simpa [neg2, unit178] using c275
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg7, neg9, unit176] using c180
  have unit119 : (z 119 = true) := by
    simpa [neg2, unit176, neg8] using c229
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit176] using c223
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c268
  simpa [unit121, unit120, unit122] using c317

theorem derive57_3009 (z : ℕ → Bool)
    (c3008 : ¬ (z 125 = true) ∨ ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 239 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    : ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ (z 239 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg6, neg7, neg8, neg9, neg10] using c3008
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, neg0] using c518
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  simpa [unit126, unit127, neg5, neg4] using c623

theorem derive57_3010 (z : ℕ → Bool)
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c2980 : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c2997 : (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 345 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2998 : (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 345 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c2988 : (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ (z 189 = true) ∨ (z 307 = true) ∨ (z 247 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c3006 : (z 183 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c448 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 293 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3009 : ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ (z 239 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    : (z 307 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit325 : (z 325 = true) := by
    simpa [neg18, neg19] using c2041
  have unit270 : (z 270 = true) := by
    simpa [neg17, neg7] using c2133
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, neg8, neg17, neg18] using c2985
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg18, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg6, unit322] using c1792
  have unit319 : (z 319 = true) := by
    simpa [unit320, neg6] using c1741
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit268, unit320, neg6, neg7, neg8, neg9, neg16, neg17, neg18, neg19, neg20] using c2980
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit314 : (z 314 = true) := by
    simpa [neg1, unit316, neg22] using c2997
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg1, unit314] using c1392
  have unit311 : (z 311 = true) := by
    simpa [unit312, neg1] using c1341
  have unit293 : (z 293 = true) := by
    simpa [neg10, neg11] using c341
  have unit308 : (z 308 = true) := by
    simpa [neg0, unit311, neg22] using c2998
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg0, unit308] using c1092
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg0] using c1041
  have unit247 : (z 247 = true) := by
    simpa [neg6, neg7, neg8, neg3, neg0, unit306, neg4, neg1, neg2, neg5, neg9, neg16, neg17, neg18, neg19, neg20, neg21, neg22] using c2988
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg4, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg20, unit247, unit305] using c946
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg3, neg5, unit247] using c886
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit244 : (z 244 = true) := by
    simpa [neg5, unit246] using c833
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit304, unit246, neg4] using c935
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg5, unit303, unit302] using c845
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg20, unit244, unit302] using c796
  have unit188 : (z 188 = true) := by
    simpa [neg3, unit190] using c875
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c741
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg2, unit244, unit188] using c781
  have unit185 : (z 185 = true) := by
    simpa [neg2, unit187] using c725
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit187, neg5, unit244] using c787
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg5, unit187, neg3] using c827
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c734
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c683
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit242, unit300, unit299] using c695
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg20, unit241, unit299] using c646
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c591
  have unit183 : (z 183 = true) := by
    simpa [unit296, unit297, unit241, unit242, unit185, neg2, neg10, neg12, neg13, neg14, neg15, neg20, neg21] using c3006
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit297, unit183, unit241] using c588
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit185] using c626
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, unit297, unit296] using c545
  have unit128 : (z 128 = true) := by
    simpa [neg2, unit185, unit184] using c679
  have unit240 : (z 240 = true) := by
    simpa [unit298, unit242, unit184] using c635
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, neg22, unit293] using c448
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c534
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit240, unit184] using c581
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg21, neg10, unit294] using c393
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c483
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, unit238] using c435
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg11, neg12, unit235] using c285
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit177, unit180, unit236, unit128, unit184, unit239, unit183, neg13, neg14, neg15] using c3009
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit124, unit180, unit182] using c478
  have unit125 : (z 125 = true) := by
    simpa [unit181, unit182, unit183] using c528
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit131] using c767
  simpa [unit129, unit128, unit130] using c718

theorem derive57_3011 (z : ℕ → Bool)
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true))
    : (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 181 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit293 : (z 293 = true) := by
    simpa [neg6, neg7] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg0, neg6, unit293] using c394
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg1] using c384
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, neg0, neg2] using c435
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg7, neg8, unit235] using c285
  have unit178 : (z 178 = true) := by
    simpa [neg0, unit180, neg4] using c377
  have unit179 : (z 179 = true) := by
    simpa [unit180, neg3] using c425
  have unit121 : (z 121 = true) := by
    simpa [unit177, unit178, unit179] using c328
  simpa [neg5, neg4, unit179, unit121] using c374

theorem derive57_3012 (z : ℕ → Bool)
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3011 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 181 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    : (z 238 = true) ∨ (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit237 : (z 237 = true) := by
    simpa [neg0, neg2] using c483
  have unit236 : (z 236 = true) := by
    simpa [unit237, neg0, neg1, neg3, neg4, neg5, neg6, neg7] using c3011
  have unit294 : (z 294 = true) := by
    simpa [neg8, neg5, unit236] using c393
  simpa [neg0, unit237, unit294, unit236] using c440

theorem derive57_3013 (z : ℕ → Bool)
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c3012 : (z 238 = true) ∨ (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 344 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c3001 : (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    : (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg0, neg3, neg4] using c530
  have unit238 : (z 238 = true) := by
    simpa [unit181, neg0, neg1, neg2, neg5, neg6, neg8, neg10] using c3012
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit181, neg0, unit238] using c487
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c434
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit179 : (z 179 = true) := by
    simpa [neg1, unit236, unit238, neg6, neg7, neg8, neg9] using c3001
  have unit177 : (z 177 = true) := by
    simpa [neg8, neg7, unit235] using c286
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg2, neg1, unit179] using c374
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg8, neg9, unit177] using c230
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit121, neg1] using c318
  simpa [unit120, unit119, unit121] using c267

theorem derive57_3014 (z : ℕ → Bool)
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c3001 : (z 179 = true) ∨ ¬ (z 122 = true) ∨ (z 236 = true) ∨ ¬ (z 238 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c374 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 121 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    : (z 236 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit293 : (z 293 = true) := by
    simpa [neg5, neg6] using c341
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg0, neg5, unit293] using c394
  have unit179 : (z 179 = true) := by
    simpa [neg3, neg0, neg1, neg6, neg7, neg8, neg9] using c3001
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg4, neg3, unit179] using c374
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit121, neg3] using c318
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg8, unit119, neg9] using c230
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit177, neg8, neg7] using c286
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit121, unit177, unit179] using c328
  have unit237 : (z 237 = true) := by
    simpa [neg0, unit235] using c383
  have unit180 : (z 180 = true) := by
    simpa [neg0, unit178, neg3] using c377
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit295, unit237, neg2] using c488
  simpa [unit181, unit180, unit237, unit179] using c432

theorem derive57_3015 (z : ℕ → Bool)
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit235 : (z 235 = true) := by
    simpa [neg2, neg0] using c334
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg1, neg2, neg0] using c338
  have unit177 : (z 177 = true) := by
    simpa [neg3, neg2, unit235] using c286
  have unit176 : (z 176 = true) := by
    simpa [neg4, unit177] using c226
  simpa [unit178, unit177, neg2, unit176] using c282

theorem derive57_3016 (z : ℕ → Bool)
    (c3014 : (z 236 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    : (z 236 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg2] using c3014
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, neg1] using c484
  simpa [unit237, neg0, unit238] using c433

theorem derive57_3017 (z : ℕ → Bool)
    (c3015 : ¬ (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c3013 : (z 239 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true))
    (c3016 : (z 236 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 122 = true) ∨ (z 123 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true))
    : ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg3, neg5, neg6, neg7] using c3015
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg1, neg0] using c468
  have unit122 : (z 122 = true) := by
    simpa [unit123, neg1] using c417
  have unit239 : (z 239 = true) := by
    simpa [unit122, unit123, neg0, neg2, neg3, neg4, neg5, neg6, neg7, neg8] using c3013
  simpa [unit236, unit239, neg7, unit122, unit123, neg3, neg4, neg5, neg6] using c3016

theorem derive57_3018 (z : ℕ → Bool)
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg0, neg1] using c484
  simpa [unit237, neg2, neg0] using c433

theorem derive57_3020 (z : ℕ → Bool)
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    : (z 237 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 123 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 236 = true) ∨ ¬ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit238 : (z 238 = true) := by
    simpa [neg1, neg5] using c3018
  have unit181 : (z 181 = true) := by
    simpa [neg0, unit238, neg1] using c486
  have unit235 : (z 235 = true) := by
    simpa [neg5, neg0] using c383
  have unit182 : (z 182 = true) := by
    simpa [unit181, neg4] using c526
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, neg2, unit181] using c430
  have unit178 : (z 178 = true) := by
    simpa [neg5, unit235, neg6] using c337
  have unit180 : (z 180 = true) := by
    simpa [neg3, unit181, unit182] using c478
  simpa [unit179, unit178, unit180] using c376

theorem derive57_3023 (z : ℕ → Bool)
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    : ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ (z 128 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit185 : (z 185 = true) := by
    simpa [neg0, neg1, neg3] using c632
  simpa [neg2, neg4, unit185, neg0] using c679

theorem derive57_3024 (z : ℕ → Bool)
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg0, neg1] using c626
  simpa [unit185, neg0, neg2] using c675

theorem derive57_3025 (z : ℕ → Bool)
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1089 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 251 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1145 : (z 251 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true))
    (c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true))
    : (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 311 = true) ∨ (z 312 = true) ∨ (z 248 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg4] using c1033
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, unit250, neg1] using c1089
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit253, neg2] using c1246
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit251, unit309, neg1] using c1145
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit254 : (z 254 = true) := by
    simpa [neg3, neg2, unit310] using c1295
  simpa [unit252, unit253, unit310, unit254] using c1239

theorem derive57_3026 (z : ℕ → Bool)
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true))
    (c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    : (z 308 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 312 = true) ∨ (z 313 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit311 : (z 311 = true) := by
    simpa [neg5, neg6] using c1341
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg2] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, neg0] using c1191
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit310, unit311] using c1244
  have unit254 : (z 254 = true) := by
    simpa [neg5, unit311, unit310] using c1295
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit310, unit254] using c1239
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg5, unit254, neg3] using c1338
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg6, unit255, neg4] using c1388
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c1325
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit198, unit197, unit254] using c1282
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c1226
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c1175
  have unit251 : (z 251 = true) := by
    simpa [unit195, unit252, unit253] using c1186
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg0, unit194, unit252] using c1138
  simpa [unit250, neg1, unit251] using c1084

theorem derive57_3027 (z : ℕ → Bool)
    (c3026 : (z 308 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 312 = true) ∨ (z 313 = true))
    (c1145 : (z 251 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c2953 : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 312 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit308 : (z 308 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5, neg6] using c3026
  have unit251 : (z 251 = true) := by
    simpa [neg0, unit308, neg2] using c1145
  have unit310 : ¬ (z 310 = true) := by
    simpa [neg0, unit308] using c1192
  have unit250 : (z 250 = true) := by
    simpa [neg1, unit251] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit308, unit250] using c1140
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg9, unit310, neg5] using c1293
  have unit192 : (z 192 = true) := by
    simpa [neg8, neg1, unit250] using c1036
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg7] using c2958
  have unit193 : (z 193 = true) := by
    simpa [unit192, neg1, unit191] using c1032
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit251, unit193] using c1132
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit252, unit194] using c1182
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, unit195, unit251] using c1188
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit198 : (z 198 = true) := by
    simpa [unit254, unit255, neg3] using c1336
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit255, neg3, neg4, unit254, neg6] using c2953
  simpa [unit197, unit196, unit198] using c1276

theorem derive57_3028 (z : ℕ → Bool)
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c2980 : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c2997 : (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 345 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c3010 : (z 307 = true) ∨ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c3025 : (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 311 = true) ∨ (z 312 = true) ∨ (z 248 = true) ∨ (z 343 = true))
    (c3026 : (z 308 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 312 = true) ∨ (z 313 = true))
    (c3027 : (z 309 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 312 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c1198 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 308 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    : (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit325 : (z 325 = true) := by
    simpa [neg17, neg18] using c2041
  have unit270 : (z 270 = true) := by
    simpa [neg16, neg6] using c2133
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, neg7, neg16, neg17] using c2985
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg17, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg5, unit322] using c1792
  have unit319 : (z 319 = true) := by
    simpa [unit320, neg5] using c1741
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit268, unit320, neg5, neg6, neg7, neg8, neg15, neg16, neg17, neg18, neg19] using c2980
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit314 : (z 314 = true) := by
    simpa [neg0, unit316, neg21] using c2997
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg0, unit314] using c1392
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit316] using c1492
  have unit311 : (z 311 = true) := by
    simpa [unit312, neg0] using c1341
  have unit259 : (z 259 = true) := by
    simpa [unit317, unit316, unit315] using c1545
  have unit257 : (z 257 = true) := by
    simpa [neg0, unit314, unit315] using c1444
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit259] using c1484
  have unit256 : (z 256 = true) := by
    simpa [unit257, unit314, unit258] using c1439
  have unit307 : (z 307 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21] using c3010
  have unit249 : (z 249 = true) := by
    simpa [unit307, unit311, unit312, neg3, neg19] using c3025
  have unit308 : (z 308 = true) := by
    simpa [unit249, unit307, unit256, unit257, unit312, neg0] using c3026
  have unit309 : (z 309 = true) := by
    simpa [unit249, unit307, unit256, unit257, unit312, neg0, neg2, neg3, neg20] using c3027
  have unit310 : (z 310 = true) := by
    simpa [unit309, neg21, unit308] using c1198
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg19, unit309, unit311] using c1246
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg20, unit307, unit309] using c1146
  have unit254 : (z 254 = true) := by
    simpa [unit312, unit311, unit310] using c1295
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit253] using c1183
  simpa [unit253, unit252, unit254] using c1234

theorem derive57_3029 (z : ℕ → Bool)
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1198 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 308 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit312 : (z 312 = true) := by
    simpa [neg1, neg3] using c1342
  have unit310 : (z 310 = true) := by
    simpa [neg0, neg8, neg2] using c1198
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg6, neg0, neg1] using c1246
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg7, unit310, unit312] using c1296
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit254, unit255, unit312] using c1339
  have unit314 : (z 314 = true) := by
    simpa [unit256, neg3, unit312] using c1395
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit315 : (z 315 = true) := by
    simpa [unit314, neg4] using c1492
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit259 : (z 259 = true) := by
    simpa [neg5, neg4, unit315] using c1545
  simpa [unit257, unit258, unit315, unit259] using c1489

theorem derive57_3030 (z : ℕ → Bool)
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1140 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg1, neg0, neg2] using c2927
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg0, neg1, neg2] using c1140
  simpa [unit249, neg3, unit250] using c1033

theorem derive57_3031 (z : ℕ → Bool)
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c3029 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1145 : (z 251 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1294 : (z 254 = true) ∨ (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 312 = true))
    (c3030 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1188 : (z 309 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1089 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 251 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    : ¬ (z 311 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit312 : (z 312 = true) := by
    simpa [neg0, neg3] using c1342
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg1, neg3, neg6, neg7, neg8, neg9, neg10] using c3029
  have unit251 : (z 251 = true) := by
    simpa [unit309, neg1, neg2] using c1145
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, neg1] using c1192
  have unit254 : (z 254 = true) := by
    simpa [unit310, neg0, unit312] using c1294
  have unit252 : (z 252 = true) := by
    simpa [unit251, neg1, neg5] using c3030
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit254] using c1234
  have unit250 : (z 250 = true) := by
    simpa [unit251, neg1, unit252] using c1139
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit310, unit252, unit254] using c1238
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, unit251, unit253] using c1188
  have unit249 : (z 249 = true) := by
    simpa [unit250, neg2, unit251] using c1089
  have unit192 : (z 192 = true) := by
    simpa [neg5, unit249, unit250] using c1036
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c1175
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg4] using c2958
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  simpa [unit195, unit194, unit251, unit193] using c1132

theorem derive57_3032 (z : ℕ → Bool)
    (c3031 : ¬ (z 311 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1347 : (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 313 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : ¬ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg8, neg9, neg10] using c3031
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, neg10, neg2] using c1347
  have unit310 : (z 310 = true) := by
    simpa [unit311, unit312] using c1291
  have unit309 : (z 309 = true) := by
    simpa [neg0, unit310] using c1192
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg9, neg1, unit309] using c1146
  have unit253 : (z 253 = true) := by
    simpa [unit311, unit310, unit309] using c1245
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit309, unit253] using c1189
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit252, unit253, unit310] using c1239
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit255, unit256, neg2] using c1389
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit258, unit259, neg5] using c1539
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c1584
  simpa [unit261, unit260, neg7] using c1633

theorem derive57_3033 (z : ℕ → Bool)
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ (z 309 = true) ∨ ¬ (z 313 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit311 : (z 311 = true) := by
    simpa [neg5, neg2, neg0] using c1243
  have unit312 : (z 312 = true) := by
    simpa [unit311, neg3] using c1342
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg6, neg1, unit312] using c1296
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, neg0] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit255, unit256, neg3] using c1389
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg5, unit256, unit312] using c1396
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, neg3] using c1442
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  simpa [neg5, unit315, neg4, unit259] using c1543

theorem derive57_3034 (z : ℕ → Bool)
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2911 : (z 248 = true) ∨ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 250 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 299 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    : (z 251 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, neg5] using c1142
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit309, neg0, neg3] using c1185
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg0, neg2] using c1134
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, neg1] using c1176
  have unit249 : (z 249 = true) := by
    simpa [unit250, neg0] using c1083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit250, neg4, neg5] using c1095
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c1125
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg7, unit249] using c984
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, neg5] using c1042
  have unit246 : (z 246 = true) := by
    simpa [unit247, neg7] using c933
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c991
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg7, unit305, unit306, unit249, unit250, unit193] using c2911
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit247, unit305, unit304] using c945
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg8, unit246] using c834
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit243 : (z 243 = true) := by
    simpa [unit244, neg8] using c783
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c841
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg6, unit244, unit243] using c737
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit244, unit302, unit301] using c795
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c684
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit297 : (z 297 = true) := by
    simpa [neg9, unit298] using c592
  simpa [unit241, unit299, unit298, unit297] using c645

theorem derive57_3035 (z : ℕ → Bool)
    (c3034 : (z 251 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    : ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 296 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit251 : (z 251 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg2] using c3034
  have unit195 : (z 195 = true) := by
    simpa [neg3, neg1, unit251] using c1187
  have unit194 : (z 194 = true) := by
    simpa [unit195, neg1, neg0] using c1181
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg4, unit194, neg1] using c1138
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit250, unit251] using c1084
  simpa [unit249, neg7, unit250] using c1033

theorem derive57_3036 (z : ℕ → Bool)
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    : ¬ (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit195 : (z 195 = true) := by
    simpa [neg3, neg2, neg0] using c1187
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg1, unit195, neg2] using c1182
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c1126
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1075
  have unit250 : (z 250 = true) := by
    simpa [unit194, neg0, neg2] using c1136
  have unit249 : (z 249 = true) := by
    simpa [unit193, unit250, neg0] using c1086
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg4] using c2958
  simpa [unit193, unit192, unit249, unit191] using c1032

theorem derive57_3037 (z : ℕ → Bool)
    (c3035 : ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 296 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c3036 : ¬ (z 251 = true) ∨ (z 196 = true) ∨ ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 189 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    : ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, neg8, neg1, neg2, neg3, neg4, neg6, neg7] using c3035
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit196, neg0, neg1, neg5] using c3036
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, neg0] using c1134
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c1083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit250, neg2, neg3] using c1095
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg6, unit249] using c984
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, neg3] using c1042
  have unit246 : (z 246 = true) := by
    simpa [unit247, neg6] using c933
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c991
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit247, unit305, unit304] using c945
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg7, unit246] using c834
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit243 : (z 243 = true) := by
    simpa [unit244, neg7] using c783
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c841
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg4, unit244, unit243] using c737
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit244, unit302, unit301] using c795
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c684
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c742
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit297 : (z 297 = true) := by
    simpa [neg8, unit298] using c592
  simpa [unit241, unit299, unit298, unit297] using c645

theorem derive57_3038 (z : ℕ → Bool)
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    : ¬ (z 249 = true) ∨ ¬ (z 251 = true) ∨ (z 308 = true) ∨ (z 248 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg1] using c1084
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg3, neg0, unit250] using c1039
  simpa [neg4, unit306, neg2, unit250] using c1093

theorem derive57_3039 (z : ℕ → Bool)
    (c3032 : ¬ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c3033 : ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ (z 309 = true) ∨ ¬ (z 313 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c3037 : ¬ (z 252 = true) ∨ (z 253 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c3038 : ¬ (z 249 = true) ∨ ¬ (z 251 = true) ∨ (z 308 = true) ∨ (z 248 = true) ∨ (z 343 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1089 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 251 = true))
    : ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ ¬ (z 296 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg6, neg7, neg8, neg10, neg11, neg12] using c3032
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg0] using c1142
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit310, unit309, neg1, neg7, neg10, neg11] using c3033
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit308, neg0, neg2, neg3, neg4, neg5, neg9] using c3037
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c1183
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit251, unit308, neg4, neg10] using c3038
  have unit250 : (z 250 = true) := by
    simpa [unit249, neg4] using c1033
  simpa [unit249, unit250, neg0, unit251] using c1089

theorem derive57_3040 (z : ℕ → Bool)
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c2998 : (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 345 = true))
    (c1197 : (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 310 = true))
    (c1347 : (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 313 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    : (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1] using c1141
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg0, neg1, neg3] using c2998
  have unit310 : ¬ (z 310 = true) := by
    simpa [neg0, unit309, neg3] using c1197
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, neg3, neg2] using c1347
  simpa [unit311, unit310, unit312] using c1291

theorem derive57_3041 (z : ℕ → Bool)
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2969 : ¬ (z 251 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 248 = true))
    (c3030 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg2, neg1] using c1092
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg2] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg5, unit306, unit305] using c995
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, neg4, neg2, neg5] using c2969
  have unit252 : (z 252 = true) := by
    simpa [neg0, neg1, neg5] using c3030
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg1, unit252] using c1139
  have unit247 : (z 247 = true) := by
    simpa [neg5, unit249] using c983
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit250, neg0] using c1086
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg4, neg6, unit247] using c886
  have unit244 : (z 244 = true) := by
    simpa [neg6, unit246] using c833
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit304, unit246, neg5] using c935
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg4] using c925
  have unit188 : (z 188 = true) := by
    simpa [neg4, unit190] using c875
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit193] using c1026
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit249, unit191, unit193] using c1030
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg3, unit244, unit188] using c781
  have unit134 : (z 134 = true) := by
    simpa [unit190, unit191, unit192] using c978
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg6, unit187, neg4] using c827
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit135, unit134, unit191] using c974
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit133] using c867
  simpa [unit133, unit132, unit134] using c918

theorem derive57_3042 (z : ℕ → Bool)
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2937 : ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 195 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true) ∨ (z 303 = true) ∨ (z 245 = true))
    : ¬ (z 252 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 313 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit254 : (z 254 = true) := by
    simpa [neg4, neg2, neg5, neg3] using c2919
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg6, neg4, neg3] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, neg3] using c942
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit254] using c1234
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg1, neg0, unit254] using c1238
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg2, neg0] using c1134
  have unit195 : (z 195 = true) := by
    simpa [neg2, neg0, unit253] using c1186
  have unit249 : (z 249 = true) := by
    simpa [unit250, neg2] using c1083
  simpa [unit249, neg4, neg6, unit195, unit196, neg5, neg3, unit303, neg7] using c2937

theorem derive57_3043 (z : ℕ → Bool)
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2944 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 306 = true) ∨ (z 248 = true) ∨ ¬ (z 305 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2958 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ (z 189 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c2928 : (z 252 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 190 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    : ¬ (z 249 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit250 : (z 250 = true) := by
    simpa [neg2, neg1] using c1133
  have unit253 : (z 253 = true) := by
    simpa [neg1, neg2] using c1183
  have unit254 : (z 254 = true) := by
    simpa [neg4, neg2, neg6, neg3] using c2919
  have unit196 : (z 196 = true) := by
    simpa [neg1, unit253, unit254] using c1236
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg9, neg0] using c984
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg6, neg0, neg4, neg9, neg3] using c2944
  have unit192 : (z 192 = true) := by
    simpa [neg9, neg0, unit250] using c1036
  have unit193 : (z 193 = true) := by
    simpa [neg2, unit250, neg0] using c1087
  have unit246 : (z 246 = true) := by
    simpa [unit247, neg9] using c933
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit195] using c1126
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg8] using c2958
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg2, unit193, unit195] using c1130
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg10, unit246] using c834
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg1, unit194, unit196] using c1180
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1117
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, unit193] using c1074
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1018
  have unit190 : (z 190 = true) := by
    simpa [unit134, unit191, unit192] using c978
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c967
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg8, unit190] using c876
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg1, unit190, neg8, neg0, neg5, neg9] using c2928
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit244, neg7, unit188] using c777
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c868
  simpa [unit131, unit130, unit132] using c817

theorem derive57_3044 (z : ℕ → Bool)
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c2980 : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c3015 : ¬ (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3028 : (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c3039 : ¬ (z 307 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ ¬ (z 296 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c3040 : (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 345 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3041 : ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c3042 : ¬ (z 252 = true) ∨ (z 310 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 313 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c3043 : ¬ (z 249 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ ¬ (z 305 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 313 = true) ∨ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c3006 : (z 183 = true) ∨ ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 292 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c3009 : ¬ (z 124 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ (z 239 = true) ∨ ¬ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c3017 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 183 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ ¬ (z 234 = true) ∨ (z 233 = true) ∨ ¬ (z 175 = true) ∨ (z 344 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    : (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 292 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit325 : (z 325 = true) := by
    simpa [neg16, neg17] using c2041
  have unit270 : (z 270 = true) := by
    simpa [neg15, neg5] using c2133
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, neg6, neg15, neg16] using c2985
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, neg16, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg4, unit322] using c1792
  have unit319 : (z 319 = true) := by
    simpa [unit320, neg4] using c1741
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit268, unit320, neg4, neg5, neg6, neg7, neg14, neg15, neg16, neg17, neg18] using c2980
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit293 : (z 293 = true) := by
    simpa [neg8, neg9] using c341
  have unit234 : (z 234 = true) := by
    simpa [neg10, neg11] using c233
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg8, unit234, neg10, neg12] using c3015
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, neg8, unit293] using c394
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit294, unit293] using c442
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit313 : (z 313 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20] using c3028
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit313, neg0, neg1, neg2, neg3, unit316, unit317, unit262, unit296, neg18, neg19, neg20] using c3039
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit313, neg20] using c3040
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit307, unit308] using c1092
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit307] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg2, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit303, unit302] using c845
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c792
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c741
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit308, unit307, neg0, neg1, neg2, neg3] using c3041
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit310, unit251, unit305, unit306, unit313, neg2, neg3] using c3042
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit252, unit251, unit305, unit306, unit308, unit313, neg0, neg1, neg2, neg3] using c3043
  have unit247 : (z 247 = true) := by
    simpa [neg2, unit249] using c983
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg1, neg3, unit247] using c886
  have unit244 : (z 244 = true) := by
    simpa [neg3, unit246] using c833
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit304, unit246, neg2] using c935
  have unit188 : (z 188 = true) := by
    simpa [neg1, unit190] using c875
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit244, unit188] using c781
  have unit185 : (z 185 = true) := by
    simpa [neg0, unit187] using c725
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit187, neg3, unit244] using c787
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit243, unit244] using c734
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c683
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit242, unit300, unit299] using c695
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg18, unit241, unit299] using c646
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg19, unit295, unit297] using c543
  have unit183 : (z 183 = true) := by
    simpa [unit296, unit297, unit241, unit242, unit185, neg0, neg8, neg10, neg11, neg12, neg13, neg18, neg19] using c3006
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg0] using c3024
  have unit128 : (z 128 = true) := by
    simpa [neg0, unit185, unit184] using c679
  have unit240 : (z 240 = true) := by
    simpa [unit298, unit242, unit184] using c635
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c534
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit240, unit184] using c581
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c483
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, unit236, unit238] using c435
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c384
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg9, neg10, unit235] using c285
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit177, unit180, unit236, unit128, unit184, unit239, unit183, neg11, neg12, neg13] using c3009
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit183, neg8, neg9, unit234, neg10, neg12, neg19] using c3017
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit124, unit180, unit182] using c478
  simpa [unit125, unit181, unit182, unit183] using c528

theorem derive57_3045 (z : ℕ → Bool)
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c2923 : ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 242 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    : ¬ (z 184 = true) ∨ (z 180 = true) ∨ (z 238 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg3, neg0] using c576
  have unit124 : (z 124 = true) := by
    simpa [neg5, neg0, neg3, neg4] using c2923
  simpa [neg2, neg1, unit182, unit124] using c477

theorem derive57_3046 (z : ℕ → Bool)
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c922 : (z 190 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c872 : (z 189 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c1072 : (z 193 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    : ¬ (z 192 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) ∨ (z 190 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit191 : (z 191 = true) := by
    simpa [neg4, neg7] using c925
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg5, neg0] using c1076
  have unit135 : (z 135 = true) := by
    simpa [neg5, neg0, unit191] using c1029
  have unit134 : (z 134 = true) := by
    simpa [neg4, unit191, neg0] using c978
  have unit138 : (z 138 = true) := by
    simpa [unit194, neg1, neg6] using c1178
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit191, unit135] using c973
  have unit136 : (z 136 = true) := by
    simpa [unit135, neg0, unit134] using c1024
  have unit76 : ¬ (z 76 = true) := by
    simpa [neg4, neg2, unit134] using c922
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit194, unit136, unit138] using c1122
  have unit75 : ¬ (z 75 = true) := by
    simpa [neg7, neg3, unit133] using c872
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit138] using c1118
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit79 : ¬ (z 79 = true) := by
    simpa [neg5, unit135, unit137] using c1072
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  simpa [unit79, unit78, unit80] using c1059

theorem derive57_3047 (z : ℕ → Bool)
    (c3046 : ¬ (z 192 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) ∨ (z 190 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true) ∨ (z 189 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1128 : (z 137 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    : ¬ (z 195 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) ∨ (z 190 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 189 = true) ∨ (z 248 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg7] using c3046
  have unit194 : (z 194 = true) := by
    simpa [neg4, unit192] using c1075
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg8, neg3, unit192] using c977
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg6, unit194, neg5] using c1180
  have unit137 : (z 137 = true) := by
    simpa [neg4, unit194, neg0] using c1128
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit138, unit137, unit194] using c1124
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1068
  simpa [unit135, unit134, unit136] using c1017

theorem derive57_3048 (z : ℕ → Bool)
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg0, neg2] using c1176
  simpa [unit194, neg1, neg0] using c1125

theorem derive57_3049 (z : ℕ → Bool)
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    (c3047 : ¬ (z 195 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true) ∨ (z 190 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 189 = true) ∨ (z 248 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    : (z 249 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ (z 304 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit247 : (z 247 = true) := by
    simpa [neg8, neg0] using c983
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg5, neg0, neg3] using c1085
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg7, neg9, unit247] using c886
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg4, unit246, neg8] using c935
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg7] using c925
  have unit188 : (z 188 = true) := by
    simpa [neg7, unit190] using c875
  have unit187 : (z 187 = true) := by
    simpa [neg6, unit188] using c776
  have unit131 : (z 131 = true) := by
    simpa [neg7, unit188, unit187] using c829
  have unit195 : (z 195 = true) := by
    simpa [unit193, neg1] using c3048
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit195, unit131, unit190, unit193, neg1, neg2, neg7, neg8] using c3047
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c868
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit192 : (z 192 = true) := by
    simpa [neg8, unit190, unit134] using c977
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  simpa [unit135, unit193, unit192, unit191] using c1029

theorem derive57_3050 (z : ℕ → Bool)
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    : (z 244 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit243 : (z 243 = true) := by
    simpa [neg0, neg4] using c783
  have unit242 : (z 242 = true) := by
    simpa [neg2, neg0, neg3] using c735
  have unit298 : (z 298 = true) := by
    simpa [neg7, neg2, unit242] using c693
  have unit241 : (z 241 = true) := by
    simpa [unit242, neg1, unit243] using c689
  have unit297 : (z 297 = true) := by
    simpa [neg5, unit298] using c592
  simpa [neg6, unit241, unit297, neg1] using c646

theorem derive57_3051 (z : ℕ → Bool)
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2919 : (z 306 = true) ∨ (z 251 = true) ∨ (z 254 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c3049 : (z 249 = true) ∨ ¬ (z 196 = true) ∨ (z 252 = true) ∨ (z 251 = true) ∨ (z 304 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true))
    : (z 251 = true) ∨ ¬ (z 313 = true) ∨ (z 249 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit250 : (z 250 = true) := by
    simpa [neg2, neg7] using c1033
  have unit305 : (z 305 = true) := by
    simpa [neg3, neg4] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg7, neg3, unit305] using c995
  have unit254 : (z 254 = true) := by
    simpa [neg3, neg0, neg1, unit305] using c2919
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, unit250] using c1134
  have unit253 : (z 253 = true) := by
    simpa [unit252, neg0] using c1183
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit253, unit254] using c1236
  simpa [neg2, unit196, unit252, neg0, unit304, neg4, neg5, neg6, neg7, neg8] using c3049

theorem derive57_3052 (z : ℕ → Bool)
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg0, neg1] using c618
  have unit125 : (z 125 = true) := by
    simpa [unit126, neg0] using c567
  have unit181 : (z 181 = true) := by
    simpa [neg5, neg4, unit125] using c527
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit126, unit125, neg2] using c524
  simpa [unit124, neg3, unit181, neg2] using c478

theorem derive57_3053 (z : ℕ → Bool)
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c3052 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c570 : (z 69 = true) ∨ (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 127 = true))
    (c566 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 68 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true))
    (c416 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 65 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    : (z 124 = true) ∨ ¬ (z 128 = true) ∨ (z 177 = true) ∨ (z 184 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true) ∨ (z 236 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit182 : (z 182 = true) := by
    simpa [neg5, neg3] using c575
  have unit127 : (z 127 = true) := by
    simpa [neg1, unit182, neg4, neg5, neg6] using c3052
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg0, neg4, unit182] using c478
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg6, unit181, neg5] using c527
  have unit179 : (z 179 = true) := by
    simpa [neg4, unit181] using c425
  have unit126 : (z 126 = true) := by
    simpa [unit125, neg0] using c517
  have unit123 : (z 123 = true) := by
    simpa [neg0, unit125] using c467
  have unit70 : ¬ (z 70 = true) := by
    simpa [neg3, unit126, neg1] using c622
  have unit69 : (z 69 = true) := by
    simpa [unit125, unit126, unit127] using c570
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit70, unit69, unit126] using c566
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit68, unit69] using c510
  have unit66 : (z 66 = true) := by
    simpa [unit67, unit68] using c459
  have unit122 : (z 122 = true) := by
    simpa [neg4, neg0, unit66] using c419
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit67, unit66, unit123] using c416
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit179, unit123] using c373
  have unit178 : (z 178 = true) := by
    simpa [neg7, neg4, unit122] using c377
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c360
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit178, unit122] using c323
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, unit178] using c276
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c309
  have unit118 : (z 118 = true) := by
    simpa [unit176, neg8, neg9] using c179
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg2, unit63, unit121] using c272
  simpa [unit119, unit118, unit120] using c218

theorem derive57_3054 (z : ℕ → Bool)
    (c379 : (z 122 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c328 : (z 121 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c222 : (z 176 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    : ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit122 : (z 122 = true) := by
    simpa [neg3, neg1, neg0] using c379
  have unit121 : (z 121 = true) := by
    simpa [neg2, neg0, neg1] using c328
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, neg0] using c276
  have unit120 : (z 120 = true) := by
    simpa [unit121, neg0, unit122] using c323
  have unit118 : (z 118 = true) := by
    simpa [unit176, neg6, neg7] using c179
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c218
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit176, unit118, unit120] using c222
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg2, unit119, unit121] using c272
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg6, unit119] using c173
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg7, unit118] using c123
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg8, unit117] using c71
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg9, unit116] using c19
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit169 : (z 169 = true) := by
    simpa [neg10, neg11, unit171] using c2773
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg12, unit112, neg10] using c2722
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit166 : (z 166 = true) := by
    simpa [neg13, unit168] using c2617
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit108 : (z 108 = true) := by
    simpa [neg5, neg4, unit166] using c2520
  simpa [unit110, unit109, unit166, unit108] using c2566

theorem derive57_3055 (z : ℕ → Bool)
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c180 : (z 232 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    : (z 178 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg3, neg0, neg2] using c377
  have unit176 : (z 176 = true) := by
    simpa [neg1, neg0] using c275
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg4, neg6, unit176] using c180
  have unit119 : (z 119 = true) := by
    simpa [neg1, unit176, neg5] using c229
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit176] using c223
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c268
  simpa [unit121, unit120, unit122] using c317

theorem derive57_3056 (z : ℕ → Bool)
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3050 : (z 244 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) ∨ ¬ (z 186 = true) ∨ (z 245 = true) ∨ ¬ (z 296 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c598 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 296 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c3045 : ¬ (z 184 = true) ∨ (z 180 = true) ∨ (z 238 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true))
    (c285 : (z 291 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c3052 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true))
    (c3053 : (z 124 = true) ∨ ¬ (z 128 = true) ∨ (z 177 = true) ∨ (z 184 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true) ∨ (z 236 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c3055 : (z 178 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ (z 236 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c3054 : ¬ (z 178 = true) ∨ ¬ (z 179 = true) ∨ (z 177 = true) ∨ (z 180 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true))
    (c179 : (z 118 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c327 : (z 235 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 121 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c572 : (z 183 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c516 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 67 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c409 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c366 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 64 = true))
    (c2916 : ¬ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 181 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true) ∨ (z 121 = true) ∨ ¬ (z 63 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    : (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 295 = true) ∨ (z 294 = true) ∨ (z 236 = true) ∨ ¬ (z 165 = true) ∨ (z 164 = true) ∨ (z 291 = true) ∨ (z 233 = true) ∨ (z 232 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ (z 226 = true) ∨ (z 167 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit296 : (z 296 = true) := by
    simpa [neg6, neg7] using c491
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg0, neg1] using c1092
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg0] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg4, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg5, unit303, unit302] using c845
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c792
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c741
  have unit244 : (z 244 = true) := by
    simpa [unit299, unit300, neg2, neg5, unit296, neg22, neg23] using c3050
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit300, neg2, unit244] using c738
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg5, unit244] using c834
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit242, unit300, unit299] using c695
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit304, unit246, neg4] using c935
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, neg24, unit296] using c598
  have unit188 : (z 188 = true) := by
    simpa [neg3, unit190] using c875
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg23, neg6, unit297] using c543
  have unit187 : (z 187 = true) := by
    simpa [neg2, unit188] using c776
  have unit243 : (z 243 = true) := by
    simpa [unit301, neg5, unit187] using c785
  have unit185 : (z 185 = true) := by
    simpa [neg2, unit243, unit187] using c731
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c684
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c633
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit297, unit239, unit241] using c585
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c534
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c483
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg7, neg8, unit238] using c435
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg8, unit237] using c384
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit180, unit238, unit183, unit242, neg2] using c3045
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg11, neg12, unit235] using c285
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit128 : (z 128 = true) := by
    simpa [unit184, unit185, neg2] using c678
  have unit127 : (z 127 = true) := by
    simpa [unit128, unit182, unit180, unit183, unit239] using c3052
  have unit124 : (z 124 = true) := by
    simpa [unit128, unit177, unit184, unit180, unit183, unit239, neg8, neg14, neg15] using c3053
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit180, neg8, neg13, neg14, neg15] using c3055
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c276
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177, unit180, neg9, neg10, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21] using c3054
  have unit118 : (z 118 = true) := by
    simpa [unit176, neg14, neg15] using c179
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, unit177, unit179] using c327
  have unit125 : (z 125 = true) := by
    simpa [unit183, unit182, unit181] using c529
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit181, unit125] using c473
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit182, unit124] using c524
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit183, unit125, unit127] using c572
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit184, unit126, unit128] using c622
  have unit68 : (z 68 = true) := by
    simpa [unit69, unit70] using c559
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit69, unit68, unit125] using c516
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit67, unit68] using c460
  have unit65 : (z 65 = true) := by
    simpa [unit66, unit67] using c409
  have unit122 : (z 122 = true) := by
    simpa [unit66, unit123, unit124] using c420
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit66, unit65, unit122] using c366
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit182, unit183, unit181, unit180, unit122, unit121] using c2916
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit121, unit122] using c318
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit64] using c259
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg14, unit119] using c173
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, unit119] using c216
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg15, unit118] using c123
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg16, unit117] using c71
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg17, unit116] using c19
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, unit116] using c64
  have unit169 : (z 169 = true) := by
    simpa [neg18, neg19, unit171] using c2773
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, neg18] using c2766
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit168 : (z 168 = true) := by
    simpa [unit112, unit169, neg18] using c2720
  simpa [unit111, neg21, unit168, unit169] using c2670

theorem derive57_3059 (z : ℕ → Bool)
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit188 : (z 188 = true) := by
    simpa [neg0, neg2] using c825
  simpa [neg0, neg1, unit188] using c776

theorem derive57_3065 (z : ℕ → Bool)
    (c298 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 290 = true))
    (c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c90 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    : ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg1, neg0, neg2] using c298
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg0] using c242
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit288] using c90
  simpa [unit289, unit288, neg2, unit287] using c148

theorem derive57_3066 (z : ℕ → Bool)
    (c448 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3065 : ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg1, neg0, neg2] using c448
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, neg0] using c392
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c341
  simpa [unit291, unit292, neg2] using c3065

theorem derive57_3067 (z : ℕ → Bool)
    (c598 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 296 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c3066 : ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg1, neg0, neg2] using c598
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, neg0] using c542
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c491
  simpa [unit294, unit295, neg2] using c3066

theorem derive57_3068 (z : ℕ → Bool)
    (c748 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 299 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c3067 : ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, neg0, neg2] using c748
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, neg0] using c692
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c641
  simpa [unit297, unit298, neg2] using c3067

theorem derive57_3069 (z : ℕ → Bool)
    (c898 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 302 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg1, neg0, neg2] using c898
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, neg0] using c842
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c791
  simpa [unit300, unit301, neg2] using c3068

theorem derive57_3070 (z : ℕ → Bool)
    (c1048 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 305 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, neg0, neg2] using c1048
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, neg0] using c992
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c941
  simpa [unit303, unit304, neg2] using c3069

theorem derive57_3071 (z : ℕ → Bool)
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3068 : ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 345 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    : ¬ (z 300 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ (z 248 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, neg2] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg1] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg4, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit301 : (z 301 = true) := by
    simpa [neg0, neg2] using c3068
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg3, neg0, unit302] using c796
  have unit245 : (z 245 = true) := by
    simpa [unit303, unit302, unit301] using c845
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit244, unit245, unit302] using c839
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  simpa [unit247, unit246, neg4] using c933

theorem derive57_3072 (z : ℕ → Bool)
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    : ¬ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 244 = true) ∨ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit242 : (z 242 = true) := by
    simpa [neg0, neg2] using c684
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg3, neg0, neg2] using c688
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg5, unit242, neg4] using c738
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, neg4] using c781
  simpa [unit188, unit187, neg1] using c826

theorem derive57_3073 (z : ℕ → Bool)
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    : (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit242 : (z 242 = true) := by
    simpa [neg0, neg3, neg5] using c736
  have unit185 : (z 185 = true) := by
    simpa [neg1, unit242, neg3] using c686
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit185] using c726
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg0] using c775
  simpa [unit187, unit188, neg4, neg2] using c831

theorem derive57_3074 (z : ℕ → Bool)
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    : ¬ (z 238 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 240 = true) ∨ (z 296 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg2] using c534
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg3, neg0, neg2] using c538
  have unit183 : (z 183 = true) := by
    simpa [neg4, neg2, unit239] using c587
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg1] using c626
  simpa [unit182, unit183, neg2, unit184] using c581
