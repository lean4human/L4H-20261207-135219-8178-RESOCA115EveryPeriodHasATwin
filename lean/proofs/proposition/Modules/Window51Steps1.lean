import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_2559 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c44 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c148 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 257 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    : ¬ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0] using c2558
  have unit257 : (z 257 = true) := by
    simpa [neg0, neg2, neg1] using c44
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit259, neg4, unit257] using c148
  simpa [unit258, unit257, neg3, neg0] using c96

theorem derive51_2560 (z : ℕ → Bool)
    (c2559 : ¬ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c89 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c2559
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, neg0] using c38
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c89
  simpa [unit257, unit258, neg2, unit259] using c147

theorem derive51_2561 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit256, neg1] using c37
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit256, unit257, neg2] using c95
  simpa [unit258, unit257, neg0] using c142

theorem derive51_2562 (z : ℕ → Bool)
    (c2560 : ¬ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c43 : (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 257 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    : ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg0, neg2, neg1] using c2560
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, neg1] using c2561
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit306, unit256, neg0] using c43
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c90
  simpa [unit258, unit257, unit259] using c141

theorem derive51_2564 (z : ℕ → Bool)
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c40 : (z 205 = true) ∨ (z 306 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2397 : (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 304 = true))
    (c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2282 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2132 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2086 : (z 195 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1982 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 192 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1936 : (z 192 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1886 : (z 191 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c631 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 167 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c696 : (z 308 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1797 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 292 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c737 : (z 168 = true) ∨ (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c781 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 170 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c931 : (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 173 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c1040 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1048 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 275 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c1090 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 225 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1146 : (z 308 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true))
    (c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit256 : (z 256 = true) := by
    simpa [neg2] using c2557
  have unit257 : (z 257 = true) := by
    simpa [neg1, neg2] using c141
  have unit205 : (z 205 = true) := by
    simpa [neg3, unit256, unit257] using c40
  have unit206 : (z 206 = true) := by
    simpa [neg1, unit257, unit256] using c93
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit260 : (z 260 = true) := by
    simpa [neg2, neg1] using c191
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit256] using c2542
  have unit304 : (z 304 = true) := by
    simpa [unit305, neg3] using c2491
  have unit302 : (z 302 = true) := by
    simpa [neg0, neg6, unit304] using c2397
  have unit253 : (z 253 = true) := by
    simpa [unit305, unit304, neg0] using c2445
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit255] using c2484
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit305, unit253, unit255] using c2488
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg3, unit254, unit205] using c2538
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit304, unit254] using c2439
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit251 : (z 251 = true) := by
    simpa [unit252, neg0, unit253] using c2389
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, unit202, unit253] using c2432
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit204, unit154, unit205] using c27
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit302, unit252] using c2339
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg5, unit251, neg0] using c2346
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c74
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg4, unit250, unit302] using c2296
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c125
  have unit208 : (z 208 = true) := by
    simpa [unit156, unit207, unit206] using c137
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit199, unit250] using c2282
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, unit208] using c181
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, unit157, unit207] using c188
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit209, unit208] using c234
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit158, unit157] using c226
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, neg2, unit260] using c244
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [neg4, unit261, unit211] using c343
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit211] using c331
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg4, unit247, unit299] using c2146
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit247] using c2132
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit210, unit160] using c335
  have unit264 : (z 264 = true) := by
    simpa [neg5, unit262, unit212] using c393
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit263, unit211] using c390
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit245 : (z 245 = true) := by
    simpa [unit195, unit246, unit247] using c2086
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit265 : (z 265 = true) := by
    simpa [unit264, neg6, unit263] using c448
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit295 : (z 295 = true) := by
    simpa [neg5, unit297, unit245] using c2043
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg4, unit214, unit264] using c496
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, unit163, unit214] using c481
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg4, unit244, unit296] using c1996
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit244] using c1982
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg5, unit215, unit265] using c546
  have unit216 : (z 216 = true) := by
    simpa [unit164, unit215, unit214] using c537
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit242 : (z 242 = true) := by
    simpa [unit192, unit243, unit244] using c1936
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit266] using c591
  have unit166 : (z 166 = true) := by
    simpa [unit165, unit164] using c575
  have unit217 : (z 217 = true) := by
    simpa [unit165, unit216, unit215] using c587
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit241 : (z 241 = true) := by
    simpa [unit191, unit242, unit243] using c1886
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit165, unit166, unit217] using c631
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit268, unit216] using c640
  have unit269 : (z 269 = true) := by
    simpa [neg4, unit267, unit217] using c643
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit291 : (z 291 = true) := by
    simpa [neg4, unit293, unit241] using c1843
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit190, unit241] using c1832
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg5, unit218, unit268] using c696
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : (z 290 = true) := by
    simpa [unit291, neg6, unit292] using c1797
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit220 : (z 220 = true) := by
    simpa [unit168, unit219, unit218] using c737
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit272 : (z 272 = true) := by
    simpa [neg4, unit270, unit220] using c793
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit290, unit240] using c1739
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg5, unit239, unit291] using c1746
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, unit220] using c781
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit271, unit169, unit219] using c788
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg4, unit238, unit290] using c1696
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit238] using c1682
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit289, unit187, unit239] using c1688
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit170] using c875
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit222, unit172] using c935
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit276 : (z 276 = true) := by
    simpa [neg5, unit274, unit224] using c993
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit171, unit172, unit223] using c931
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit276, unit224] using c1040
  have unit277 : (z 277 = true) := by
    simpa [unit276, neg6, unit275] using c1048
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg4, unit235, unit287] using c1546
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, unit235] using c1532
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit236, unit184] using c1535
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit277, unit225] using c1090
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit233 : (z 233 = true) := by
    simpa [unit183, unit234, unit235] using c1486
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg5, unit227, unit277] using c1146
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit284, unit234] using c1439
  have unit283 : (z 283 = true) := by
    simpa [neg5, unit285, unit233] using c1443
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit174, unit175, unit226] using c1081
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg4, unit232, unit284] using c1396
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit228 : (z 228 = true) := by
    simpa [unit176, unit227, unit226] using c1137
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit229 : (z 229 = true) := by
    simpa [unit177, unit228, unit227] using c1187
  simpa [neg4, unit279, unit281, unit229] using c1243

theorem derive51_2565 (z : ℕ → Bool)
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c447 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 265 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 264 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true) ∨ (z 266 = true) ∨ (z 267 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit265 : (z 265 = true) := by
    simpa [neg3, neg4] using c541
  have unit257 : (z 257 = true) := by
    simpa [neg7, neg8] using c141
  have unit256 : (z 256 = true) := by
    simpa [neg8] using c2557
  have unit206 : (z 206 = true) := by
    simpa [neg7, unit257, unit256] using c93
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, neg6] using c88
  have unit255 : (z 255 = true) := by
    simpa [neg6, unit256, unit206] using c35
  have unit263 : (z 263 = true) := by
    simpa [neg0, neg11, unit265] using c447
  have unit214 : (z 214 = true) := by
    simpa [neg3, unit265, neg0] using c495
  have unit215 : (z 215 = true) := by
    simpa [unit214, neg1] using c534
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg3, unit214, neg1] using c538
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg4, unit215, neg2] using c588
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit265, unit215] using c489
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c525
  have unit212 : (z 212 = true) := by
    simpa [unit213, neg0, unit214] using c439
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit214] using c482
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit263, unit213] using c389
  have unit262 : ¬ (z 262 = true) := by
    simpa [neg10, unit212, neg0] using c396
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c426
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg9, unit211, unit263] using c346
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c375
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg10, neg8, unit261] using c243
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit262, unit160, unit212] using c338
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit157 : (z 157 = true) := by
    simpa [unit209, unit208, unit207] using c187
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg7, unit206, unit208] using c138
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c126
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c73
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit155, unit154, neg6] using c28
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit154] using c2526
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, neg6] using c2536
  simpa [unit203, neg5, unit254, unit255] using c2486

theorem derive51_2566 (z : ℕ → Bool)
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    : ¬ (z 209 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit257 : (z 257 = true) := by
    simpa [neg5, neg6] using c141
  have unit256 : (z 256 = true) := by
    simpa [neg6] using c2557
  have unit206 : (z 206 = true) := by
    simpa [neg5, unit257, unit256] using c93
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, neg4] using c88
  have unit255 : (z 255 = true) := by
    simpa [neg4, unit256, unit206] using c35
  have unit208 : (z 208 = true) := by
    simpa [unit207, neg0] using c184
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg6, unit207, neg0] using c188
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg5, unit206, unit208] using c138
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c125
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit206] using c80
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit154, unit155] using c22
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit154] using c2525
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, neg4] using c2536
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2, unit254] using c2434
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, unit254] using c2482
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg3, neg1, unit252] using c2335
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c2426
  simpa [unit201, unit200, unit202] using c2375

theorem derive51_2567 (z : ℕ → Bool)
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg6, neg0, neg5] using c2538
  have unit203 : (z 203 = true) := by
    simpa [neg2, neg0, neg4] using c2486
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2, neg0] using c2434
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit204, unit203, neg0] using c2482
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg3, neg1, unit252] using c2335
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c2426
  simpa [unit201, unit200, unit202] using c2375

theorem derive51_2568 (z : ℕ → Bool)
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c2565 : ¬ (z 264 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true) ∨ (z 266 = true) ∨ (z 267 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 267 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg0, neg2] using c592
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg2, neg3] using c644
  have unit265 : (z 265 = true) := by
    simpa [unit266, neg0] using c541
  have unit216 : (z 216 = true) := by
    simpa [unit217, neg2, neg1] using c639
  have unit264 : (z 264 = true) := by
    simpa [neg4, unit265] using c442
  simpa [unit264, unit216, unit217, unit266, neg0, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c2565

theorem derive51_2569 (z : ℕ → Bool)
    (c695 : (z 218 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2568 : (z 267 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    : ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit218 : (z 218 = true) := by
    simpa [neg3, neg1, neg0] using c695
  have unit267 : (z 267 = true) := by
    simpa [unit218, neg0, neg1, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c2568
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg9, unit267, neg1] using c646
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit217, unit218, neg1] using c689
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  simpa [unit220, unit219, neg2] using c783

theorem derive51_2570 (z : ℕ → Bool)
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    : (z 220 = true) ∨ (z 218 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 274 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit222 : (z 222 = true) := by
    simpa [neg2, neg0] using c833
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg3, neg1, neg0] using c735
  have unit172 : ¬ (z 172 = true) := by
    simpa [neg6, unit222, neg5] using c938
  have unit171 : (z 171 = true) := by
    simpa [neg2, unit222, neg4] using c886
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit172, unit171, unit222] using c882
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c826
  simpa [unit169, unit168, unit170] using c775

theorem derive51_2571 (z : ℕ → Bool)
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1132 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 175 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    : ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit225 : (z 225 = true) := by
    simpa [neg3, neg4] using c1034
  have unit174 : (z 174 = true) := by
    simpa [neg0, neg3, neg1] using c982
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, neg0] using c1032
  have unit176 : (z 176 = true) := by
    simpa [unit175, neg4, unit174] using c1082
  have unit177 : (z 177 = true) := by
    simpa [unit176, neg2, unit175] using c1132
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg6, unit176, neg4] using c1138
  have unit230 : (z 230 = true) := by
    simpa [neg5, unit228] using c1233
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg9, unit230, neg8] using c1338
  have unit179 : (z 179 = true) := by
    simpa [neg5, unit230, neg7] using c1286
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit230] using c1282
  simpa [unit178, unit177, unit179] using c1226

theorem derive51_2572 (z : ℕ → Bool)
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2569 : ¬ (z 268 = true) ∨ ¬ (z 269 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c2570 : (z 220 = true) ∨ (z 218 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 274 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c2571 : ¬ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    : (z 271 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 224 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit272 : (z 272 = true) := by
    simpa [neg4, neg5] using c891
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg0, unit272] using c792
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg18, neg0, neg4] using c843
  have unit269 : (z 269 = true) := by
    simpa [unit270, neg0] using c741
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit221, unit270, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c2569
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg18, unit268, unit270] using c693
  have unit220 : (z 220 = true) := by
    simpa [unit218, unit221, unit270, neg1, neg3, neg5] using c2570
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit172 : (z 172 = true) := by
    simpa [unit222, neg1, neg3] using c936
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, neg2, neg3, neg6, neg7, neg8, neg9, neg10, neg11] using c2571
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit173, unit172, neg1] using c932
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit172] using c876
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c825
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit220] using c782
  have unit219 : (z 219 = true) := by
    simpa [neg0, unit221, unit169] using c785
  simpa [unit168, unit218, unit219, unit220] using c736

theorem derive51_2573 (z : ℕ → Bool)
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1047 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 277 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1090 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 225 = true))
    (c989 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 225 = true))
    (c2572 : (z 271 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 224 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c845 : (z 221 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c981 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 174 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    : (z 274 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit226 : (z 226 = true) := by
    simpa [neg4, neg2, neg1] using c1095
  have unit275 : (z 275 = true) := by
    simpa [neg1, neg18, neg2] using c1047
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg0, unit275] using c942
  have unit224 : (z 224 = true) := by
    simpa [neg0, unit275, neg1] using c994
  have unit272 : (z 272 = true) := by
    simpa [unit273, neg0] using c891
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit226] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, neg2, unit225] using c1090
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit275, unit225] using c989
  have unit271 : (z 271 = true) := by
    simpa [unit223, unit227, unit224, unit273, neg0, unit226, neg3, neg4, neg6, neg7, neg8, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c2572
  have unit221 : (z 221 = true) := by
    simpa [unit273, unit272, unit271] using c845
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit223] using c884
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit273, unit221, unit223] using c888
  have unit172 : ¬ (z 172 = true) := by
    simpa [neg0, unit222, unit224] using c938
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit172, unit173, unit224] using c981
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, unit227] using c1131
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg4, unit176, unit226] using c1138
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c1176
  have unit230 : (z 230 = true) := by
    simpa [neg3, unit228] using c1233
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c1225
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg8, unit230, neg7] using c1338
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c1326
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c1375
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, neg9] using c1431
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c1476
  have unit235 : (z 235 = true) := by
    simpa [unit183, neg5, neg9] using c1487
  simpa [unit184, neg10, unit235, neg5] using c1537

theorem derive51_2574 (z : ℕ → Bool)
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2573 : (z 274 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1039 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 226 = true))
    (c1089 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 227 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    : ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit226 : (z 226 = true) := by
    simpa [neg3, neg1, neg0] using c1095
  have unit274 : (z 274 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c2573
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg16, unit274, neg0] using c996
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, neg0, unit226] using c1039
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit225, unit226, neg1] using c1089
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  simpa [unit228, unit227, neg2] using c1183

theorem derive51_2575 (z : ℕ → Bool)
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1135 : (z 278 = true) ∨ (z 226 = true) ∨ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    : (z 228 = true) ∨ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit230 : (z 230 = true) := by
    simpa [neg2, neg0] using c1233
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg3, neg1, neg0] using c1135
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg6, unit230, neg5] using c1338
  have unit179 : (z 179 = true) := by
    simpa [neg2, unit230, neg4] using c1286
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit230] using c1282
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c1226
  simpa [unit177, unit176, unit178] using c1175

theorem derive51_2576 (z : ℕ → Bool)
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1230 : (z 229 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1267 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    : ¬ (z 227 = true) ∨ ¬ (z 228 = true) ∨ (z 226 = true) ∨ (z 229 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg3, neg1] using c1234
  have unit180 : (z 180 = true) := by
    simpa [unit230, neg5, neg6] using c1336
  have unit177 : (z 177 = true) := by
    simpa [neg3, neg1, neg0] using c1187
  have unit176 : (z 176 = true) := by
    simpa [neg2, neg0, neg1] using c1136
  have unit178 : (z 178 = true) := by
    simpa [unit177, neg1, unit176] using c1182
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c1276
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit230, unit178, unit180] using c1280
  have unit181 : (z 181 = true) := by
    simpa [unit180, neg5, unit179] using c1332
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg3, unit177, unit179] using c1230
  have unit182 : (z 182 = true) := by
    simpa [unit181, neg6, unit180] using c1382
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c1267
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg7, unit181] using c1432
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg4, unit182] using c1482
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit180] using c1323
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg9, unit183, neg7] using c1488
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c1368
  have unit237 : (z 237 = true) := by
    simpa [neg8, unit235] using c1583
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c1417
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit183] using c1473
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg12, unit237, neg11] using c1688
  have unit186 : (z 186 = true) := by
    simpa [neg8, unit237, neg10] using c1636
  have unit185 : (z 185 = true) := by
    simpa [unit133, unit184, unit183] using c1529
  simpa [unit187, unit186, unit237, unit185] using c1632

theorem derive51_2577 (z : ℕ → Bool)
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    : ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit182 : (z 182 = true) := by
    simpa [neg0, neg3, neg1] using c1382
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg4, neg0] using c1432
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg2, unit182] using c1482
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg6, unit183, neg4] using c1488
  have unit237 : (z 237 = true) := by
    simpa [neg5, unit235] using c1583
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg9, unit237, neg8] using c1688
  have unit186 : (z 186 = true) := by
    simpa [neg5, unit237, neg7] using c1636
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, unit237] using c1632
  simpa [unit185, unit184, unit186] using c1576

theorem derive51_2578 (z : ℕ → Bool)
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2574 : ¬ (z 276 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1093 : (z 307 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true))
    (c2575 : (z 228 = true) ∨ (z 226 = true) ∨ (z 229 = true) ∨ (z 278 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 282 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c2576 : ¬ (z 227 = true) ∨ ¬ (z 228 = true) ∨ (z 226 = true) ∨ (z 229 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c2577 : ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    : (z 279 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit280 : (z 280 = true) := by
    simpa [neg4, neg5] using c1291
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg0, unit280] using c1192
  have unit229 : ¬ (z 229 = true) := by
    simpa [neg17, neg0, neg4] using c1243
  have unit277 : (z 277 = true) := by
    simpa [unit278, neg0] using c1141
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit229, unit278, neg1, neg2, neg3, neg5, neg6, neg7, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c2574
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg17, unit276, unit278] using c1093
  have unit228 : (z 228 = true) := by
    simpa [unit226, unit229, unit278, neg2, neg3, neg5] using c2575
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit180 : (z 180 = true) := by
    simpa [unit230, neg2, neg3] using c1336
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit226, unit229, neg1, neg2, neg3, neg6, neg7, neg8, neg9, neg10, neg11] using c2576
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg0, unit227, unit229] using c1185
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, neg1, neg3, neg6, neg7, neg8, neg9, neg10, neg11] using c2577
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit181, unit180, neg2] using c1332
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c1276
  simpa [unit178, unit177, unit179] using c1225

theorem derive51_2579 (z : ℕ → Bool)
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1394 : (z 232 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1389 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 233 = true))
    (c1440 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 232 = true))
    (c2578 : (z 279 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit233 : (z 233 = true) := by
    simpa [neg4, neg2, neg1] using c1445
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg1] using c1342
  have unit232 : (z 232 = true) := by
    simpa [neg0, neg1, neg2] using c1394
  have unit280 : (z 280 = true) := by
    simpa [unit281, neg0] using c1291
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg1, unit233] using c1389
  have unit234 : (z 234 = true) := by
    simpa [unit233, neg2, unit232] using c1440
  have unit279 : (z 279 = true) := by
    simpa [unit234, unit231, unit232, unit281, neg0, unit233, neg3, neg4, neg5, neg7, neg8, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c2578
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit280, unit279] using c1245
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit231] using c1284
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit281, unit229, unit231] using c1288
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, unit230, unit232] using c1338
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit232] using c1381
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c1426
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c1475
  have unit235 : (z 235 = true) := by
    simpa [unit183, unit234, unit233] using c1487
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit235] using c1531
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg3, unit235] using c1584
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c1576
  have unit187 : (z 187 = true) := by
    simpa [unit237, neg5, neg7] using c1686
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, neg5] using c1681
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c1726
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c1775
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, neg9] using c1831
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c1876
  have unit243 : (z 243 = true) := by
    simpa [unit191, neg6, neg9] using c1887
  simpa [unit192, neg10, unit243, neg6] using c1937

theorem derive51_2580 (z : ℕ → Bool)
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2579 : (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1396 : (z 307 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    : ¬ (z 283 = true) ∨ ¬ (z 284 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit233 : (z 233 = true) := by
    simpa [neg3, neg1, neg0] using c1445
  have unit282 : (z 282 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c2579
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg15, unit282, neg1] using c1396
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit232, unit233, neg1] using c1439
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  simpa [unit235, unit234, neg2] using c1533

theorem derive51_2581 (z : ℕ → Bool)
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1485 : (z 285 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    : (z 235 = true) ∨ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit237 : (z 237 = true) := by
    simpa [neg2, neg0] using c1583
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg3, neg1, neg0] using c1485
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg6, unit237, neg5] using c1688
  have unit186 : (z 186 = true) := by
    simpa [neg2, unit237, neg4] using c1636
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, unit237] using c1632
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  simpa [unit184, unit183, unit185] using c1525

theorem derive51_2582 (z : ℕ → Bool)
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1524 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 132 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c1428 : (z 131 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1374 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1267 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1295 : (z 230 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1224 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 126 = true))
    (c1227 : (z 229 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 127 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1178 : (z 126 = true) ∨ (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 178 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1128 : (z 125 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1089 : (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 227 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1081 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 176 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1028 : (z 123 = true) ∨ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 175 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c728 : (z 117 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c688 : (z 269 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c543 : (z 308 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 215 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    : (z 232 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 281 = true) ∨ (z 233 = true) ∨ (z 282 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg6, neg2] using c1584
  have unit231 : (z 231 = true) := by
    simpa [neg0, neg4] using c1383
  have unit234 : (z 234 = true) := by
    simpa [neg4, neg0] using c1433
  have unit184 : (z 184 = true) := by
    simpa [neg6, neg2, unit234] using c1537
  have unit183 : (z 183 = true) := by
    simpa [neg4, unit234, neg2] using c1486
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit234, unit184] using c1481
  have unit185 : (z 185 = true) := by
    simpa [unit184, neg2, unit183] using c1532
  have unit186 : (z 186 = true) := by
    simpa [unit185, neg1] using c1626
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit237, unit185, neg1] using c1630
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg6, unit184, unit186] using c1580
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c1567
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit134, unit133, unit184] using c1524
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c1468
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit132] using c1417
  have unit181 : (z 181 = true) := by
    simpa [unit131, unit182, unit183] using c1428
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, unit130, unit182] using c1380
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c1326
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit131, unit130, unit181] using c1374
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit180, neg0, unit231] using c1337
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c1275
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit129, unit130] using c1318
  have unit127 : (z 127 = true) := by
    simpa [unit128, unit129] using c1267
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit230, neg5, neg3] using c1295
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit128, unit127, unit178] using c1224
  have unit177 : (z 177 = true) := by
    simpa [unit229, unit179, unit127] using c1227
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit280, neg3] using c1242
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit126, unit127] using c1168
  have unit227 : (z 227 = true) := by
    simpa [unit279, unit229, unit177] using c1185
  have unit176 : (z 176 = true) := by
    simpa [unit126, unit177, unit178] using c1178
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit280] using c1191
  have unit124 : (z 124 = true) := by
    simpa [unit125, unit126] using c1117
  have unit175 : (z 175 = true) := by
    simpa [unit125, unit176, unit177] using c1128
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit278, unit228] using c1139
  have unit277 : (z 277 = true) := by
    simpa [neg9, unit279, unit227] using c1143
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit277, unit227] using c1089
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit125, unit124, unit175] using c1074
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit226, unit176] using c1081
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg8, unit226, unit278] using c1096
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit123, unit124] using c1018
  have unit173 : (z 173 = true) := by
    simpa [unit123, unit174, unit175] using c1028
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit276, unit174, unit226] using c1038
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c1042
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit123] using c967
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit275, unit173, unit225] using c988
  have unit172 : (z 172 = true) := by
    simpa [unit122, unit173, unit174] using c978
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit122, unit121, unit172] using c924
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit223, unit121, unit173] using c930
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c933
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, unit275, unit274] using c945
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c868
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit172] using c876
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit171, unit223, unit222] using c887
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c817
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c825
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c834
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c841
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit169] using c774
  have unit168 : (z 168 = true) := by
    simpa [unit220, unit170, unit118] using c777
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c783
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit220, unit272, unit271] using c795
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c718
  have unit167 : (z 167 = true) := by
    simpa [unit117, unit168, unit169] using c728
  have unit218 : (z 218 = true) := by
    simpa [unit270, unit220, unit168] using c735
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c742
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c667
  have unit166 : (z 166 = true) := by
    simpa [unit116, unit167, unit168] using c678
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit269, unit167, unit219] using c688
  have unit268 : (z 268 = true) := by
    simpa [neg9, unit270, unit218] using c693
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit217, unit115, unit167] using c630
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c634
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit217, unit269, unit268] using c645
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c576
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit217] using c583
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c592
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit164, unit216, unit215] using c537
  have unit265 : (z 265 = true) := by
    simpa [neg9, unit267, unit215] using c543
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit214, unit266, unit265] using c495
  simpa [unit264, neg7, unit265] using c442

theorem derive51_2583 (z : ℕ → Bool)
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2182 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    : (z 136 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 135 = true) ∨ (z 244 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 253 = true) ∨ (z 303 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit245 : (z 245 = true) := by
    simpa [neg6, neg1] using c1983
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg0, neg5] using c1668
  have unit138 : (z 138 = true) := by
    simpa [unit137, neg0] using c1717
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, neg4] using c1773
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1818
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1867
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, neg2] using c1923
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg1, unit141, neg3] using c1930
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1968
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, neg2] using c1976
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c2017
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c2025
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit194, neg6, unit245] using c2036
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit195] using c2073
  have unit196 : (z 196 = true) := by
    simpa [unit246, unit194, unit144] using c2077
  have unit248 : (z 248 = true) := by
    simpa [neg7, unit246] using c2133
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c2118
  have unit197 : (z 197 = true) := by
    simpa [unit145, unit196, unit195] using c2129
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit248, unit196] using c2182
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit145] using c2167
  have unit249 : (z 249 = true) := by
    simpa [neg9, neg7, unit197] using c2185
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit146, unit147, unit198] using c2223
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit249, unit197] using c2232
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg8, unit249] using c2284
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147] using c2268
  have unit200 : (z 200 = true) := by
    simpa [unit148, unit199, unit198] using c2279
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg11, unit251, neg10] using c2385
  simpa [unit149, unit201, unit200, unit199] using c2329

theorem derive51_2584 (z : ℕ → Bool)
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    : ¬ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 195 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true) ∨ (z 247 = true) ∨ (z 250 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit197 : (z 197 = true) := by
    simpa [neg5, neg1, neg0] using c2186
  have unit198 : (z 198 = true) := by
    simpa [neg6, neg0, neg1] using c2237
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg1, unit198] using c2181
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg5, neg2, unit197] using c2130
  have unit144 : (z 144 = true) := by
    simpa [neg3, neg2, unit196] using c2078
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, neg2] using c2074
  simpa [unit143, neg4, unit144] using c2018

theorem derive51_2585 (z : ℕ → Bool)
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1628 : (z 135 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2583 : (z 136 = true) ∨ (z 243 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 135 = true) ∨ (z 244 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c1674 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1724 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1774 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 137 = true))
    (c1824 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1980 : (z 244 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2584 : ¬ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 195 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true) ∨ (z 247 = true) ∨ (z 250 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2185 : (z 299 = true) ∨ (z 247 = true) ∨ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    : (z 185 = true) ∨ (z 184 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ (z 293 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 253 = true) ∨ (z 303 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit240 : (z 240 = true) := by
    simpa [neg5, neg6] using c1784
  have unit252 : (z 252 = true) := by
    simpa [neg14, neg11] using c2433
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg1] using c1575
  have unit135 : (z 135 = true) := by
    simpa [neg0, unit186, neg2] using c1628
  have unit188 : (z 188 = true) := by
    simpa [neg2, neg3, unit186] using c1682
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg5, neg2] using c1732
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit240, unit188] using c1782
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg6, unit189] using c1832
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg4, unit190] using c1882
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg8, unit191, neg6] using c1888
  have unit245 : (z 245 = true) := by
    simpa [neg7, unit243] using c1983
  have unit136 : (z 136 = true) := by
    simpa [unit243, unit192, unit191, unit189, unit135, neg7, neg9, neg12, neg13, neg14, neg15] using c2583
  have unit137 : (z 137 = true) := by
    simpa [unit136, neg2, unit135] using c1674
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit188, unit136] using c1724
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit189, unit137] using c1774
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit190, unit138] using c1824
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit191, unit139] using c1874
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit192, unit140] using c1924
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit243, unit141, unit191] using c1930
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg7, unit142, unit192] using c1980
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c2025
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit194, neg7, unit245] using c2036
  have unit248 : (z 248 = true) := by
    simpa [neg9, unit246] using c2133
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit195, unit194, unit142, neg9, neg12] using c2584
  have unit251 : (z 251 = true) := by
    simpa [neg12, unit249] using c2283
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg13, neg9, unit249] using c2185
  have unit200 : (z 200 = true) := by
    simpa [neg12, unit251, unit252] using c2336
  have unit201 : (z 201 = true) := by
    simpa [neg14, unit252, unit251] using c2387
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, unit201] using c2331
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit252, unit200] using c2382
  have unit203 : (z 203 = true) := by
    simpa [unit202, neg10] using c2476
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg11, unit202, neg10] using c2480
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg14, unit201, unit203] using c2430
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit201] using c2374
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit198 : (z 198 = true) := by
    simpa [unit148, unit199, unit200] using c2278
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit246, unit194, unit196] using c2077
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  simpa [unit145, unit144, unit146] using c2117

theorem derive51_2586 (z : ℕ → Bool)
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1840 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c2580 : ¬ (z 283 = true) ∨ ¬ (z 284 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ ¬ (z 263 = true) ∨ (z 253 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2581 : (z 235 = true) ∨ (z 233 = true) ∨ (z 236 = true) ∨ (z 285 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 289 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c2582 : (z 232 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 281 = true) ∨ (z 233 = true) ∨ (z 282 = true) ∨ (z 236 = true) ∨ ¬ (z 263 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c2585 : (z 185 = true) ∨ (z 184 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true) ∨ (z 244 = true) ∨ (z 293 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1578 : (z 134 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c1682 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c2032 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 193 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    : (z 286 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit298 : (z 298 = true) := by
    simpa [neg11, neg12] using c2191
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg7, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, neg7] using c2041
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg6, unit295] using c1942
  have unit292 : (z 292 = true) := by
    simpa [unit293, neg6] using c1891
  have unit240 : (z 240 = true) := by
    simpa [neg2, neg5] using c1784
  have unit242 : (z 242 = true) := by
    simpa [neg5, unit292, unit240] using c1840
  have unit287 : (z 287 = true) := by
    simpa [neg3, neg4] using c1641
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg18, neg6, unit296] using c1993
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg18, neg7, neg11] using c2143
  have unit256 : (z 256 = true) := by
    simpa [neg17] using c2557
  have unit257 : (z 257 = true) := by
    simpa [neg16, neg17] using c141
  have unit206 : (z 206 = true) := by
    simpa [neg16, unit257, unit256] using c93
  have unit255 : (z 255 = true) := by
    simpa [neg15, unit256, unit206] using c35
  have unit204 : (z 204 = true) := by
    simpa [neg8, unit255, neg15] using c2536
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg0, unit287] using c1542
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg19, neg0, neg3] using c1593
  have unit284 : (z 284 = true) := by
    simpa [unit285, neg0] using c1491
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit236, unit285, neg1, unit242, neg2, neg4, neg5, unit244, neg9, neg13, neg15, neg16, neg17, neg18, neg19, neg20] using c2580
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg19, unit283, unit285] using c1443
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit235 : (z 235 = true) := by
    simpa [unit233, unit236, unit285, neg1, neg2, neg4] using c2581
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c1584
  have unit187 : (z 187 = true) := by
    simpa [unit237, neg1, neg2] using c1686
  have unit232 : (z 232 = true) := by
    simpa [unit187, unit235, unit281, unit233, unit282, unit236, neg9, neg18, neg19] using c2582
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, unit232] using c1434
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, unit234, unit236] using c1535
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit187, neg1, unit242, neg2, neg5, unit244, unit293, unit247, unit204, neg8, neg10, neg11, neg13, neg14] using c2585
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit187] using c1626
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit237, unit185, unit187] using c1630
  have unit134 : (z 134 = true) := by
    simpa [unit184, unit185, unit186] using c1578
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg1, unit186] using c1682
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1618
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg2, unit187] using c1732
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit240, unit188] using c1782
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1667
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg5, unit189] using c1832
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit188] using c1723
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit242, unit190] using c1882
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit293, unit191, neg5] using c1888
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1768
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1817
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit191] using c1873
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1918
  have unit193 : (z 193 = true) := by
    simpa [unit141, unit192, unit191] using c1929
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1967
  have unit194 : (z 194 = true) := by
    simpa [unit142, unit193, unit192] using c1979
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit245, unit193] using c2032
  have unit246 : (z 246 = true) := by
    simpa [unit296, unit244, unit194] using c2035
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit142, unit143, unit194] using c2023
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit246, unit194] using c2082
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c2134
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit144, unit143] using c2068
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c2183
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg12, unit248, neg10] using c2235
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit144] using c2117
  have unit197 : (z 197 = true) := by
    simpa [unit145, unit196, unit195] using c2129
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg10, unit249] using c2284
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c2226
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit145, unit146, unit197] using c2173
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg14, unit251, neg13] using c2385
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit251, unit199, unit201] using c2327
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c2218
  simpa [unit148, unit147, unit149] using c2267

theorem derive51_2587 (z : ℕ → Bool)
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1797 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 292 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1744 : (z 239 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1840 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 240 = true))
    (c1739 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 240 = true))
    (c2586 : (z 286 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 241 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1638 : (z 288 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    : (z 289 = true) ∨ ¬ (z 291 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit298 : (z 298 = true) := by
    simpa [neg7, neg8] using c2191
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg3, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, neg3] using c2041
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg2, unit295] using c1942
  have unit292 : (z 292 = true) := by
    simpa [unit293, neg2] using c1891
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit292, neg1] using c1845
  have unit290 : (z 290 = true) := by
    simpa [neg1, neg16, unit292] using c1797
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg14, neg2, unit296] using c1993
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg14, neg3, neg7] using c2143
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, unit290] using c1692
  have unit239 : (z 239 = true) := by
    simpa [neg0, unit290, neg1] using c1744
  have unit287 : (z 287 = true) := by
    simpa [unit288, neg0] using c1641
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit241] using c1784
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit292, unit240] using c1840
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit290, unit240] using c1739
  have unit286 : (z 286 = true) := by
    simpa [unit238, unit239, unit288, neg0, unit241, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16] using c2586
  have unit236 : (z 236 = true) := by
    simpa [unit288, unit287, unit286] using c1595
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit238] using c1634
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit288, unit236, unit238] using c1638
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit237, unit239] using c1688
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c1675
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit239] using c1731
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c1776
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c1825
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit242] using c1881
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit293, unit191, unit241] using c1888
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1926
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c1983
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1975
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit245] using c2031
  have unit246 : (z 246 = true) := by
    simpa [unit296, unit244, unit194] using c2035
  simpa [unit195, unit247, unit246, unit245] using c2087

theorem derive51_2588 (z : ℕ → Bool)
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c2587 : (z 289 = true) ∨ ¬ (z 291 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    : ¬ (z 291 = true) ∨ (z 294 = true) ∨ (z 297 = true) ∨ (z 254 = true) ∨ ¬ (z 263 = true) ∨ (z 250 = true) ∨ (z 299 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit298 : (z 298 = true) := by
    simpa [neg6, neg7] using c2191
  have unit296 : ¬ (z 296 = true) := by
    simpa [neg2, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, neg2] using c2041
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg1, unit295] using c1942
  have unit292 : (z 292 = true) := by
    simpa [unit293, neg1] using c1891
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg13, neg1, unit296] using c1993
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit292, neg0] using c1845
  have unit289 : (z 289 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c2587
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg14, unit289, neg0] using c1746
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, neg0, unit241] using c1789
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit240, unit241, unit292] using c1839
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c1884
  simpa [unit243, unit242, unit244] using c1933

theorem derive51_2589 (z : ℕ → Bool)
    (c2219 : (z 198 = true) ∨ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    : (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg5, neg4, neg0] using c2219
  have unit150 : (z 150 = true) := by
    simpa [neg3, neg0] using c2317
  have unit151 : (z 151 = true) := by
    simpa [unit150, neg1] using c2418
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg2, unit150, neg1] using c2422
  have unit99 : (z 99 = true) := by
    simpa [neg3, unit150, unit151] using c2370
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  simpa [unit97, unit96, unit98] using c2259

theorem derive51_2590 (z : ℕ → Bool)
    (c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    : ¬ (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg1, neg0, neg3] using c1380
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg3] using c1376
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, neg3, neg2] using c1423
  simpa [unit131, neg4, neg3, unit181] using c1429

theorem derive51_2592 (z : ℕ → Bool)
    (c1122 : (z 176 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1171 : (z 75 = true) ∨ (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 125 = true))
    (c1165 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 76 = true))
    (c1210 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    : ¬ (z 124 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 126 = true) ∨ (z 176 = true) ∨ (z 127 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit74 : ¬ (z 74 = true) := by
    simpa [neg3, neg0, neg2] using c1122
  have unit125 : (z 125 = true) := by
    simpa [neg0, neg2] using c1118
  have unit75 : (z 75 = true) := by
    simpa [neg4, neg2, unit125] using c1171
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, neg2] using c1165
  simpa [unit76, unit75, neg1] using c1210

theorem derive51_2593 (z : ℕ → Bool)
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg0, neg1] using c1026
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg0, neg4, neg2] using c1037
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg0] using c975
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, neg2] using c984
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c933
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, neg5, neg3] using c945
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, neg3] using c892
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c841
  have unit270 : (z 270 = true) := by
    simpa [neg6, unit271] using c742
  have unit220 : (z 220 = true) := by
    simpa [unit272, unit271, unit270] using c795
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit222] using c834
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit272, unit220, unit222] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit223, unit222, unit221] using c887
  simpa [unit170, unit171, unit222, unit172] using c881

theorem derive51_2594 (z : ℕ → Bool)
    (c1510 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    : (z 82 = true) ∨ ¬ (z 81 = true) ∨ (z 84 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit83 : ¬ (z 83 = true) := by
    simpa [neg0, neg1] using c1510
  simpa [unit83, neg0, neg2] using c1559

theorem derive51_2595 (z : ℕ → Bool)
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c1378 : (z 130 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1471 : (z 81 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c2594 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ (z 84 = true))
    (c1465 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 82 = true))
    (c1415 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 81 = true))
    (c1365 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 80 = true))
    (c1315 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 79 = true))
    (c1322 : (z 180 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1272 : (z 179 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1229 : (z 127 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c2592 : ¬ (z 124 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 126 = true) ∨ (z 176 = true) ∨ (z 127 = true))
    (c1079 : (z 124 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2593 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true))
    : ¬ (z 181 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ (z 180 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ (z 84 = true) ∨ (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit131 : (z 131 = true) := by
    simpa [neg10, neg7, neg0] using c1429
  have unit130 : (z 130 = true) := by
    simpa [neg5, neg0, neg7] using c1378
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg5, neg0] using c1326
  have unit81 : (z 81 = true) := by
    simpa [neg9, neg6, unit131] using c1471
  have unit129 : (z 129 = true) := by
    simpa [unit130, neg0, unit131] using c1373
  have unit178 : (z 178 = true) := by
    simpa [unit179, neg5] using c1275
  have unit82 : (z 82 = true) := by
    simpa [unit81, neg8] using c2594
  have unit80 : (z 80 = true) := by
    simpa [unit81, neg6, unit82] using c1465
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit131, unit81] using c1415
  have unit78 : (z 78 = true) := by
    simpa [unit79, unit130, unit80] using c1365
  have unit77 : (z 77 = true) := by
    simpa [unit78, unit129, unit79] using c1315
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg5, unit78, unit130] using c1322
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit179, unit77, unit129] using c1272
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit128] using c1217
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit127, unit179, unit178] using c1229
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit177, neg4, neg3] using c1187
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c1176
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c1125
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit77, unit126, unit176, unit127] using c2592
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit124, unit176, unit175] using c1079
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, neg3] using c1134
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c1083
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, neg2, neg1] using c1095
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, neg1] using c1042
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  simpa [unit174, unit175, unit225, unit274, unit226, unit275, neg11] using c2593

theorem derive51_2596 (z : ℕ → Bool)
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1228 : (z 127 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c2593 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1321 : (z 78 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c1079 : (z 124 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c1360 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1315 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 79 = true))
    (c1172 : (z 177 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1265 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 78 = true))
    (c1215 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 77 = true))
    : (z 176 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit178 : (z 178 = true) := by
    simpa [neg5, neg0] using c1175
  have unit175 : (z 175 = true) := by
    simpa [neg0, neg5] using c1125
  have unit127 : (z 127 = true) := by
    simpa [neg5, unit178, neg9] using c1228
  have unit128 : (z 128 = true) := by
    simpa [neg10, neg9, unit178] using c1279
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg3, neg1, neg4, neg2, neg11] using c2593
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit178, unit128] using c1223
  have unit78 : (z 78 = true) := by
    simpa [neg8, neg7, unit128] using c1321
  have unit124 : (z 124 = true) := by
    simpa [neg0, unit175, unit174] using c1079
  have unit79 : (z 79 = true) := by
    simpa [unit78, neg6] using c1360
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit126] using c1118
  have unit77 : (z 77 = true) := by
    simpa [unit78, neg7, unit79] using c1315
  have unit75 : ¬ (z 75 = true) := by
    simpa [neg5, unit125, unit127] using c1172
  have unit76 : (z 76 = true) := by
    simpa [unit77, unit128, unit78] using c1265
  simpa [unit75, unit76, unit127, unit77] using c1215

theorem derive51_2597 (z : ℕ → Bool)
    (c1129 : (z 125 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c2593 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 175 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit125 : (z 125 = true) := by
    simpa [neg7, neg2, neg0] using c1129
  have unit174 : (z 174 = true) := by
    simpa [neg0, neg5, neg3, neg6, neg4, neg8] using c2593
  have unit124 : (z 124 = true) := by
    simpa [unit125, neg2, neg1] using c1123
  simpa [neg6, unit124, unit174, neg2] using c1080

theorem derive51_2598 (z : ℕ → Bool)
    (c2597 : ¬ (z 175 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 269 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c887 : (z 171 = true) ∨ (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    : ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg2] using c2597
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, neg1] using c1076
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c1025
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit174, neg6, neg5] using c1037
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg4, unit173, neg5] using c988
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c933
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, neg4, neg3] using c945
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, neg3] using c892
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit273] using c841
  have unit270 : (z 270 = true) := by
    simpa [neg2, unit271] using c742
  have unit220 : (z 220 = true) := by
    simpa [unit272, unit271, unit270] using c795
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit222] using c834
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit272, unit220, unit222] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit223, unit222, unit221] using c887
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit171, unit222] using c881
  simpa [unit172, unit171, unit173] using c926

theorem derive51_2599 (z : ℕ → Bool)
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2596 : (z 176 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c2598 : ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true))
    : (z 177 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ (z 229 = true) ∨ (z 230 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit228 : (z 228 = true) := by
    simpa [neg7, neg8] using c1233
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg0, neg7, unit228] using c1187
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c1134
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c1083
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, neg6, neg5] using c1095
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, neg5] using c1042
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit176 : (z 176 = true) := by
    simpa [unit274, unit275, unit225, unit226, neg0, neg1, neg2, neg3, neg4, neg9, neg10] using c2596
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg0, unit176] using c1176
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg8, unit178, neg9] using c1277
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit128, neg2] using c1268
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit128] using c1217
  simpa [unit126, unit176, neg10, unit274, unit275, unit225, unit226, neg0] using c2598

theorem derive51_2600 (z : ℕ → Bool)
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1230 : (z 229 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    : ¬ (z 177 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ (z 229 = true) ∨ (z 180 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit178 : (z 178 = true) := by
    simpa [neg0, neg2] using c1226
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg3, neg0, neg2] using c1230
  have unit128 : (z 128 = true) := by
    simpa [neg4, neg2, unit178] using c1279
  simpa [unit127, unit128, neg2, neg1] using c1273

theorem derive51_2601 (z : ℕ → Bool)
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1321 : (z 78 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1315 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 79 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1265 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 78 = true))
    (c2593 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true))
    (c1215 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 77 = true))
    (c1079 : (z 124 = true) ∨ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c1165 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 76 = true))
    (c1122 : (z 176 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    : ¬ (z 128 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 230 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit178 : (z 178 = true) := by
    simpa [neg10, neg11, neg0] using c1277
  have unit78 : (z 78 = true) := by
    simpa [neg8, neg7, neg0] using c1321
  have unit127 : (z 127 = true) := by
    simpa [neg0, neg9, neg7] using c1273
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg6, unit178] using c1176
  have unit77 : (z 77 = true) := by
    simpa [unit78, neg7, neg3] using c1315
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit178, neg0] using c1223
  have unit175 : (z 175 = true) := by
    simpa [unit176, neg6] using c1125
  have unit76 : (z 76 = true) := by
    simpa [unit77, neg0, unit78] using c1265
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg4, neg1, neg5, neg2, neg12] using c2593
  have unit75 : (z 75 = true) := by
    simpa [unit76, unit127, unit77] using c1215
  have unit124 : (z 124 = true) := by
    simpa [unit176, unit175, unit174] using c1079
  have unit74 : (z 74 = true) := by
    simpa [unit75, unit126, unit76] using c1165
  simpa [unit176, unit74, unit124, unit126] using c1122

theorem derive51_2602 (z : ℕ → Bool)
    (c2601 : ¬ (z 128 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 230 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true))
    (c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c2598 : ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true))
    : ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 230 = true) ∨ (z 180 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg2] using c2601
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit128, neg7] using c1268
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit128, neg11, neg9] using c1279
  have unit126 : (z 126 = true) := by
    simpa [unit127, unit128] using c1217
  have unit176 : (z 176 = true) := by
    simpa [neg6, unit178] using c1175
  simpa [unit126, unit176, neg2, neg0, neg1, neg4, neg5, neg6] using c2598

theorem derive51_2603 (z : ℕ → Bool)
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1577 : (z 236 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 134 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1619 : (z 186 = true) ∨ (z 134 = true) ∨ (z 136 = true) ∨ ¬ (z 84 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2590 : ¬ (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2595 : ¬ (z 181 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ (z 180 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ (z 84 = true) ∨ (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 269 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1469 : (z 183 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 81 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c2600 : ¬ (z 177 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ (z 229 = true) ∨ (z 180 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c2599 : (z 177 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ (z 229 = true) ∨ (z 230 = true) ∨ (z 180 = true) ∨ ¬ (z 269 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1409 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2602 : ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true) ∨ ¬ (z 129 = true) ∨ (z 130 = true) ∨ ¬ (z 179 = true) ∨ (z 230 = true) ∨ (z 180 = true))
    : (z 184 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 135 = true) ∨ (z 136 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit234 : (z 234 = true) := by
    simpa [neg6, neg8] using c1533
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg8, neg0, neg9] using c1577
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg0, neg7] using c1526
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, neg2] using c1568
  have unit84 : ¬ (z 84 = true) := by
    simpa [neg9, unit134, neg3] using c1619
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, neg6, unit234] using c1487
  have unit182 : (z 182 = true) := by
    simpa [unit183, neg0] using c1475
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c1517
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c1434
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg5, neg4] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, neg4] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit232, unit132, unit182, unit183] using c2590
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit180, unit232, unit231] using c1337
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c1141
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit277, unit278, unit228, unit229, unit180, unit132, unit182, unit84, unit133, unit183, neg1] using c2595
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit233, unit181, unit183] using c1427
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c1325
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit183, unit131, unit133] using c1469
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit131, unit132] using c1418
  have unit129 : (z 129 = true) := by
    simpa [unit130, unit131] using c1367
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit129, unit179, unit229, unit180] using c2600
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit177, unit229, unit228] using c1187
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit177, unit129, unit130, unit179, unit277, unit278, unit229, unit230, unit180, neg1] using c2599
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c1134
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c1083
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit81] using c1409
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, unit278, unit277] using c1095
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c1042
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  simpa [unit274, unit275, neg1, unit79, unit225, unit226, unit177, unit129, unit130, unit179, unit230, unit180] using c2602

theorem derive51_2604 (z : ℕ → Bool)
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1422 : (z 182 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1472 : (z 183 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1459 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c1515 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 83 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    : ¬ (z 130 = true) ∨ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 133 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit131 : (z 131 = true) := by
    simpa [neg0, neg3] using c1418
  have unit80 : ¬ (z 80 = true) := by
    simpa [neg1, neg0, neg3] using c1422
  have unit81 : ¬ (z 81 = true) := by
    simpa [neg2, unit131, neg5] using c1472
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1459
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, neg5] using c1515
  simpa [unit83, unit82, neg4] using c1560

theorem derive51_2605 (z : ℕ → Bool)
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2593 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 274 = true) ∨ (z 226 = true) ∨ (z 275 = true) ∨ ¬ (z 269 = true))
    (c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    : (z 177 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg0, neg5, neg4] using c1187
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, neg3] using c1176
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, neg4] using c1134
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c1083
  have unit175 : (z 175 = true) := by
    simpa [unit176, neg0] using c1125
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, neg2, neg1] using c1095
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, neg1] using c1042
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit225, unit274, unit226, unit275, neg6] using c2593
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit225, unit175] using c1031
  have unit224 : (z 224 = true) := by
    simpa [unit276, unit226, unit174] using c1035
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit275, unit173, unit225] using c988
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c934
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, unit275, unit274] using c945
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c883
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit271 : (z 271 = true) := by
    simpa [neg11, unit273, unit221] using c843
  have unit270 : (z 270 = true) := by
    simpa [neg6, unit271] using c742
  have unit220 : (z 220 = true) := by
    simpa [unit272, unit271, unit270] using c795
  have unit218 : (z 218 = true) := by
    simpa [neg7, neg6, unit270] using c694
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit220] using c734
  have unit217 : (z 217 = true) := by
    simpa [unit218, neg6, unit219] using c689
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg7, neg8, unit218] using c638
  have unit165 : (z 165 = true) := by
    simpa [neg9, neg8, unit217] using c586
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, neg8] using c582
  simpa [unit164, neg10, unit165] using c526

theorem derive51_2606 (z : ℕ → Bool)
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1173 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 127 = true))
    : (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit126 : (z 126 = true) := by
    simpa [neg0, neg1] using c1117
  simpa [neg0, unit126, neg3, neg2] using c1173

theorem derive51_2607 (z : ℕ → Bool)
    (c2606 : (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit125 : (z 125 = true) := by
    simpa [neg0, neg1, neg3] using c2606
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg0, unit125, neg2] using c1123
  simpa [unit126, unit125, neg1] using c1168

theorem derive51_2608 (z : ℕ → Bool)
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c2603 : (z 184 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 135 = true) ∨ (z 136 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1621 : (z 84 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2604 : ¬ (z 130 = true) ∨ (z 182 = true) ∨ (z 183 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 133 = true))
    (c1379 : (z 130 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2605 : (z 177 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true) ∨ (z 308 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1229 : (z 127 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2607 : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c689 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 219 = true))
    (c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    : (z 145 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ (z 140 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 143 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit234 : (z 234 = true) := by
    simpa [neg3, neg6] using c1533
  have unit160 : (z 160 = true) := by
    simpa [neg14, neg15] using c275
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg24, neg22] using c2318
  have unit151 : (z 151 = true) := by
    simpa [unit150, neg24] using c2367
  have unit100 : (z 100 = true) := by
    simpa [unit150, unit151, neg23] using c2420
  have unit144 : (z 144 = true) := by
    simpa [neg0, neg25] using c2117
  have unit147 : (z 147 = true) := by
    simpa [neg25, neg0] using c2167
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg9, unit144] using c2018
  have unit141 : (z 141 = true) := by
    simpa [unit142, neg9] using c1967
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg4, unit141] using c1868
  have unit138 : (z 138 = true) := by
    simpa [unit139, neg4] using c1817
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg8, unit138] using c1718
  have unit135 : (z 135 = true) := by
    simpa [unit136, neg8] using c1667
  have unit96 : (z 96 = true) := by
    simpa [neg25, unit147, neg22] using c2220
  have unit97 : (z 97 = true) := by
    simpa [neg24, neg22, unit147] using c2271
  have unit98 : (z 98 = true) := by
    simpa [unit97, neg22, unit96] using c2266
  have unit99 : (z 99 = true) := by
    simpa [unit98, unit100] using c2360
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit151, unit99] using c2416
  have unit102 : (z 102 = true) := by
    simpa [unit101, neg23, unit100] using c2466
  have unit52 : (z 52 = true) := by
    simpa [unit102, neg21, unit101] using c2516
  have unit53 : (z 53 = true) := by
    simpa [unit52, neg20, unit102] using c12
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg19, unit52] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg18, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg17, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg16, unit55] using c216
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg15, unit56, neg17] using c222
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg14, unit57, neg16] using c272
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, neg14, unit160] using c328
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg13, unit110, unit160] using c380
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit162, neg13, neg12] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, neg12] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, neg11, neg10] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, neg10] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit184 : (z 184 = true) := by
    simpa [unit269, unit135, unit136, neg1, neg2, neg3, neg5, neg6, neg7] using c2603
  have unit134 : (z 134 = true) := by
    simpa [neg7, neg5, unit184] using c1579
  have unit133 : (z 133 = true) := by
    simpa [unit134, neg5, unit135] using c1573
  have unit84 : (z 84 = true) := by
    simpa [unit136, unit135, unit134] using c1621
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit184, unit134] using c1523
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg3, unit133, neg5] using c1530
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, neg3, unit234] using c1487
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c1476
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c1434
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg2, neg1] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, neg1] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit182, unit183, unit132, unit84, unit133] using c2604
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit130, unit182, unit181] using c1379
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit180, unit232, unit231] using c1337
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c1326
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c1275
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c1141
  have unit177 : (z 177 = true) := by
    simpa [unit277, unit278, unit178, unit228, unit229, unit269, unit268, unit216, unit215, unit163, neg26] using c2605
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit228, unit178] using c1181
  have unit227 : (z 227 = true) := by
    simpa [unit279, unit229, unit177] using c1185
  have unit127 : (z 127 = true) := by
    simpa [unit179, unit178, unit177] using c1229
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit227, unit177] using c1131
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit278, unit176, unit228] using c1138
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, unit278, unit277] using c1095
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c1084
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c1042
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c1033
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit124 : (z 124 = true) := by
    simpa [unit127, unit176, unit177] using c2607
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit226, unit124, unit176] using c1080
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c1026
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit173, unit225, unit224] using c987
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c934
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, unit275, unit274] using c945
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c883
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit271 : (z 271 = true) := by
    simpa [neg26, unit273, unit221] using c843
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit271] using c742
  have unit220 : (z 220 = true) := by
    simpa [unit272, unit271, unit270] using c795
  have unit218 : (z 218 = true) := by
    simpa [unit268, unit269, unit270] using c694
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit220] using c734
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit269, unit219] using c689
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, unit216, unit218] using c638
  have unit165 : (z 165 = true) := by
    simpa [unit215, unit216, unit217] using c586
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit216] using c582
  simpa [unit164, unit163, unit165] using c526

theorem derive51_2609 (z : ℕ → Bool)
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1244 : (z 229 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1229 : (z 127 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c2607 : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1485 : (z 285 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c837 : (z 170 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c923 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 122 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c1073 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 125 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1268 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c1317 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    : (z 278 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ (z 307 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg2, neg1] using c1234
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg2] using c1283
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg0, neg3] using c1142
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg4, neg0, neg3] using c1095
  have unit280 : (z 280 = true) := by
    simpa [unit279, neg0] using c1191
  have unit227 : (z 227 = true) := by
    simpa [unit279, neg2, neg7] using c1185
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, neg3] using c1042
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg2, unit279, unit280] using c1244
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg4, unit227] using c1084
  have unit176 : (z 176 = true) := by
    simpa [neg4, unit227, neg1] using c1136
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit281, unit280] using c1292
  have unit224 : (z 224 = true) := by
    simpa [unit225, neg4] using c1033
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit227, neg7] using c1131
  have unit178 : (z 178 = true) := by
    simpa [neg7, neg1, unit176] using c1182
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg11, unit282, neg8] using c1393
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg5, unit178] using c1276
  have unit127 : (z 127 = true) := by
    simpa [neg5, unit178, neg7] using c1229
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c1384
  have unit181 : (z 181 = true) := by
    simpa [unit180, neg5] using c1325
  have unit124 : (z 124 = true) := by
    simpa [unit127, unit176, neg7] using c2607
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg9, unit233, neg10] using c1485
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg4, unit124, unit176] using c1080
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c1026
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c975
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit173, unit225, unit224] using c987
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c934
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, unit275, unit274] using c945
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c883
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit271 : (z 271 = true) := by
    simpa [neg12, unit273, unit221] using c843
  have unit270 : (z 270 = true) := by
    simpa [neg6, unit271] using c742
  have unit220 : (z 220 = true) := by
    simpa [unit272, unit271, unit270] using c795
  have unit170 : (z 170 = true) := by
    simpa [unit222, unit221, unit220] using c837
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit172] using c876
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit222, unit170, unit172] using c880
  have unit121 : (z 121 = true) := by
    simpa [unit173, unit172, unit171] using c929
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit172] using c923
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c968
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit175] using c1073
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit178] using c1223
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c1268
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c1317
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit181] using c1373
  have unit182 : (z 182 = true) := by
    simpa [unit232, unit180, unit130] using c1377
  simpa [unit131, unit183, unit182, unit181] using c1429

theorem derive51_2610 (z : ℕ → Bool)
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c2609 : (z 278 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ (z 307 = true) ∨ (z 308 = true))
    (c1139 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 228 = true))
    (c1145 : (z 227 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c1198 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 278 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    : ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit283 : (z 283 = true) := by
    simpa [neg7, neg8] using c1441
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg1, neg0] using c1234
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg1] using c1283
  have unit278 : (z 278 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c2609
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg3, unit278, neg0] using c1139
  have unit279 : (z 279 = true) := by
    simpa [unit227, unit278, neg2] using c1145
  have unit280 : (z 280 = true) := by
    simpa [unit279, neg12, unit278] using c1198
  have unit281 : (z 281 = true) := by
    simpa [neg1, unit280, unit279] using c1245
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit283] using c1342
  have unit232 : (z 232 = true) := by
    simpa [neg7, unit283, unit282] using c1395
  simpa [unit230, unit231, unit282, unit232] using c1339

theorem derive51_2611 (z : ℕ → Bool)
    (c2610 : ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    : (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit228 : ¬ (z 228 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg9, neg13, neg14, neg15] using c2610
  have unit230 : (z 230 = true) := by
    simpa [neg0, unit228] using c1233
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg3, neg0, unit230] using c1286
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit231] using c1383
  have unit182 : (z 182 = true) := by
    simpa [unit232, unit233, neg8] using c1436
  have unit183 : (z 183 = true) := by
    simpa [neg9, neg8, unit233] using c1487
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg8, unit182] using c1482
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg9, unit183, neg10] using c1530
  have unit134 : (z 134 = true) := by
    simpa [neg11, neg10, unit184] using c1579
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, neg10] using c1573
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1618
  simpa [unit136, unit135, neg12] using c1667

theorem derive51_2612 (z : ℕ → Bool)
    (c1184 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg0, neg1] using c1184
  simpa [unit227, neg2, neg0] using c1133

theorem derive51_2615 (z : ℕ → Bool)
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg3] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, neg0] using c1291
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg2, unit281, unit280] using c1245
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  simpa [unit278, neg1, unit279] using c1141

theorem derive51_2616 (z : ℕ → Bool)
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit233 : (z 233 = true) := by
    simpa [neg0, neg2] using c1434
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg1, neg0, neg2] using c1438
  have unit183 : (z 183 = true) := by
    simpa [neg3, neg2, unit233] using c1487
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, neg2] using c1481
  simpa [unit184, unit183, neg4] using c1526

theorem derive51_2617 (z : ℕ → Bool)
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    : ¬ (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit184 : (z 184 = true) := by
    simpa [neg0, neg2] using c1526
  have unit133 : ¬ (z 133 = true) := by
    simpa [neg1, neg0, neg2] using c1530
  have unit134 : (z 134 = true) := by
    simpa [neg3, neg2, unit184] using c1579
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, neg2] using c1573
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1618
  simpa [unit136, unit135, neg4] using c1667

theorem derive51_2618 (z : ℕ → Bool)
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c2617 : ¬ (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2611 : (z 229 = true) ∨ ¬ (z 277 = true) ∨ (z 226 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    : (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg4, neg6, neg7, neg8] using c2616
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg7, neg8, neg9, neg10] using c2617
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, neg7, neg6] using c1487
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit283 : (z 283 = true) := by
    simpa [neg4, neg5] using c1441
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg4, unit283] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg0, unit232, unit231] using c1337
  have unit178 : (z 178 = true) := by
    simpa [neg1, neg0] using c1275
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit176 : (z 176 = true) := by
    simpa [neg3, unit228, unit178] using c1181
  have unit277 : (z 277 = true) := by
    simpa [unit282, unit229, unit283] using c2615
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit226 : (z 226 = true) := by
    simpa [unit229, unit277, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c2611
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  simpa [unit278, unit176, unit226, unit228] using c1138

theorem derive51_2619 (z : ℕ → Bool)
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c2617 : ¬ (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c2618 : (z 180 = true) ∨ (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    : (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg3, neg5, neg6, neg7] using c2616
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg6, neg7, neg8, neg9] using c2617
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, neg6, neg5] using c1487
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit180 : (z 180 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c2618
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg0, unit180, unit231] using c1331
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c1376
  simpa [unit182, unit181, unit183] using c1425

theorem derive51_2620 (z : ℕ → Bool)
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1379 : (z 130 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1528 : (z 133 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 179 = true) ∨ (z 183 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit184 : (z 184 = true) := by
    simpa [neg5, neg0] using c1475
  have unit130 : (z 130 = true) := by
    simpa [neg0, neg1, neg2] using c1379
  have unit134 : (z 134 = true) := by
    simpa [neg7, neg6, unit184] using c1579
  have unit133 : (z 133 = true) := by
    simpa [neg5, unit184, neg6] using c1528
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit184, unit134] using c1523
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit132] using c1418
  have unit129 : (z 129 = true) := by
    simpa [unit130, neg1, unit131] using c1373
  have unit128 : (z 128 = true) := by
    simpa [unit129, neg2, unit130] using c1323
  simpa [neg3, unit128, neg4, unit129] using c1273

theorem derive51_2621 (z : ℕ → Bool)
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c2620 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 179 = true) ∨ (z 183 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c2590 : ¬ (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true))
    (c1577 : (z 236 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 134 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    : ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 231 = true) ∨ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit181 : (z 181 = true) := by
    simpa [neg0, neg3, neg2] using c1332
  have unit182 : (z 182 = true) := by
    simpa [unit181, neg0, neg1, neg2, neg4, neg6, neg8] using c2620
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg4, unit182] using c1476
  have unit131 : (z 131 = true) := by
    simpa [neg4, unit182, unit181] using c1429
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg0, neg5, unit182, neg4] using c2590
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg7, unit184, neg8] using c1577
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c1468
  simpa [unit133, unit132, unit134] using c1517

theorem derive51_2622 (z : ℕ → Bool)
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1230 : (z 229 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c2621 : ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 231 = true) ∨ (z 183 = true) ∨ (z 232 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c2600 : ¬ (z 177 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ (z 229 = true) ∨ (z 180 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    : ¬ (z 179 = true) ∨ ¬ (z 177 = true) ∨ (z 233 = true) ∨ (z 183 = true) ∨ (z 281 = true) ∨ (z 232 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit231 : (z 231 = true) := by
    simpa [neg5, neg2] using c1383
  have unit229 : ¬ (z 229 = true) := by
    simpa [neg4, neg0, unit231] using c1288
  have unit178 : (z 178 = true) := by
    simpa [neg1, neg0] using c1226
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit229, neg1, neg0] using c1230
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit127, neg0, unit231, neg3, neg5, neg6, neg7, neg8] using c2621
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, neg0] using c1326
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg1, neg0, unit229, unit180] using c2600
  have unit128 : (z 128 = true) := by
    simpa [unit180, neg0, unit178] using c1279
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg2, unit181, neg3] using c1427
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c1318
  simpa [unit130, unit129, unit131] using c1367

theorem derive51_2623 (z : ℕ → Bool)
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1229 : (z 127 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c2607 : (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1131 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 177 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c747 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 271 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c639 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 218 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    : (z 180 = true) ∨ (z 269 = true) ∨ (z 179 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 282 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg5, neg7] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, neg5] using c1291
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg0, neg6, neg4] using c1337
  have unit178 : (z 178 = true) := by
    simpa [neg2, neg0] using c1275
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, neg4] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit127 : (z 127 = true) := by
    simpa [neg2, unit178, neg3] using c1229
  have unit277 : (z 277 = true) := by
    simpa [neg5, unit229, neg7] using c2615
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit176 : (z 176 = true) := by
    simpa [neg3, unit228, unit178] using c1181
  have unit124 : (z 124 = true) := by
    simpa [unit127, unit176, neg3] using c2607
  have unit227 : (z 227 = true) := by
    simpa [unit279, unit229, neg3] using c1185
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit227, neg3] using c1131
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit278, unit176, unit228] using c1138
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit226, unit124, unit176] using c1080
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c1084
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, unit278, unit277] using c1095
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c1026
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c1033
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c1042
  have unit274 : (z 274 = true) := by
    simpa [neg14, unit276, unit224] using c993
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit173, unit225, unit224] using c987
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c934
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit223, unit275, unit274] using c945
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c883
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c892
  have unit271 : (z 271 = true) := by
    simpa [neg14, unit273, unit221] using c843
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg1, neg15, unit271] using c747
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg13, unit270, unit272] using c793
  have unit268 : (z 268 = true) := by
    simpa [neg1, unit270] using c691
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c784
  have unit267 : (z 267 = true) := by
    simpa [neg8, unit268] using c592
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c733
  have unit217 : (z 217 = true) := by
    simpa [neg1, unit268, unit267] using c645
  have unit215 : (z 215 = true) := by
    simpa [neg9, neg8, unit267] using c544
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit268, unit218] using c639
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg8, unit216] using c539
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg9, neg10, unit215] using c488
  have unit162 : (z 162 = true) := by
    simpa [neg11, neg10, unit214] using c436
  have unit161 : (z 161 = true) := by
    simpa [neg12, unit162] using c376
  simpa [unit163, unit162, neg10, unit161] using c432

theorem derive51_2624 (z : ℕ → Bool)
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c2617 : ¬ (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2622 : ¬ (z 179 = true) ∨ ¬ (z 177 = true) ∨ (z 233 = true) ∨ (z 183 = true) ∨ (z 281 = true) ∨ (z 232 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true))
    (c2619 : (z 179 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2623 : (z 180 = true) ∨ (z 269 = true) ∨ (z 179 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 282 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    : ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit234 : (z 234 = true) := by
    simpa [neg3, neg5] using c1533
  have unit232 : ¬ (z 232 = true) := by
    simpa [neg1, unit234, neg3, neg4] using c2616
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg3, neg4, neg6, neg7] using c2617
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, neg3, unit234] using c1487
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit283 : (z 283 = true) := by
    simpa [neg1, neg2] using c1441
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg1, unit283] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit179 : ¬ (z 179 = true) := by
    simpa [neg0, unit233, unit183, unit281, unit232, neg4, neg5, neg6] using c2622
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit179, neg0, neg1, neg2, unit234, neg3, neg4, neg6, neg7, neg13, neg14, neg15] using c2619
  have unit180 : (z 180 = true) := by
    simpa [unit269, unit179, neg0, unit231, unit282, unit232, unit283, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c2623
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit231] using c1331
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c1376
  simpa [unit182, unit181, unit183] using c1425

theorem derive51_2625 (z : ℕ → Bool)
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c539 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 216 = true))
    (c488 : (z 265 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    : ¬ (z 268 = true) ∨ (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit267 : (z 267 = true) := by
    simpa [neg2, neg0] using c592
  have unit217 : (z 217 = true) := by
    simpa [neg1, neg0, unit267] using c645
  have unit215 : (z 215 = true) := by
    simpa [neg3, neg2, unit267] using c544
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg2, unit216] using c539
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg3, neg4, unit215] using c488
  have unit162 : (z 162 = true) := by
    simpa [neg5, neg4, unit214] using c436
  have unit161 : (z 161 = true) := by
    simpa [neg6, unit162] using c376
  simpa [unit163, unit162, neg4, unit161] using c432

theorem derive51_2626 (z : ℕ → Bool)
    (c2625 : ¬ (z 268 = true) ∨ (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c598 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 266 = true))
    : (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c2625
  have unit267 : (z 267 = true) := by
    simpa [unit268, neg0] using c641
  simpa [unit268, unit267, neg6, neg1] using c598

theorem derive51_2627 (z : ℕ → Bool)
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c638 : (z 268 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg2, neg0] using c534
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg3, neg0, neg1] using c638
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg1] using c634
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg4, neg5, unit214] using c435
  have unit165 : (z 165 = true) := by
    simpa [neg2, neg0, unit217] using c586
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, neg0] using c582
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c526
  simpa [unit163, unit162, unit164] using c475

theorem derive51_2628 (z : ℕ → Bool)
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true))
    : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit161 : (z 161 = true) := by
    simpa [neg2, neg0] using c376
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg1, neg2, neg0] using c380
  have unit109 : (z 109 = true) := by
    simpa [neg3, neg2, unit161] using c328
  have unit108 : (z 108 = true) := by
    simpa [neg4, unit109] using c268
  simpa [unit110, unit109, neg2, unit108] using c324

theorem derive51_2629 (z : ℕ → Bool)
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2309 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg0, neg2] using c2360
  simpa [unit98, neg1, neg0] using c2309

theorem derive51_2630 (z : ℕ → Bool)
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c422 : (z 162 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c370 : (z 59 = true) ∨ (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 111 = true))
    (c310 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c366 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 58 = true))
    : ¬ (z 164 = true) ∨ (z 165 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit112 : (z 112 = true) := by
    simpa [neg6, neg2, neg0] using c478
  have unit113 : (z 113 = true) := by
    simpa [neg1, neg0, neg2] using c529
  have unit111 : (z 111 = true) := by
    simpa [unit112, neg2, unit113] using c473
  have unit60 : ¬ (z 60 = true) := by
    simpa [neg6, neg3, unit112] using c422
  have unit59 : (z 59 = true) := by
    simpa [neg4, neg3, unit111] using c370
  have unit58 : (z 58 = true) := by
    simpa [neg5, unit59] using c310
  simpa [unit60, unit59, neg3, unit58] using c366

theorem derive51_2631 (z : ℕ → Bool)
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c2605 : (z 177 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true) ∨ (z 308 = true))
    (c1145 : (z 227 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    : (z 179 = true) ∨ ¬ (z 163 = true) ∨ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 282 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg4, neg6] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, neg4] using c1291
  have unit178 : (z 178 = true) := by
    simpa [neg2, neg0] using c1225
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg0, unit178] using c1276
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit180, neg5, neg3] using c1337
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, neg3] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit277 : (z 277 = true) := by
    simpa [neg4, unit229, neg6] using c2615
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg2, unit229, unit228] using c1187
  have unit278 : (z 278 = true) := by
    simpa [neg2, unit277, unit178, unit228, unit229, neg10, neg7, neg8, neg9, neg1, neg11] using c2605
  simpa [unit227, unit279, unit278, unit277] using c1145

theorem derive51_2632 (z : ℕ → Bool)
    (c1337 : (z 180 = true) ∨ (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 230 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1187 : (z 177 = true) ∨ (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 227 = true))
    (c2605 : (z 177 = true) ∨ ¬ (z 277 = true) ∨ (z 278 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ (z 229 = true) ∨ ¬ (z 269 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true) ∨ (z 308 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2598 : ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 274 = true) ∨ (z 275 = true) ∨ ¬ (z 225 = true) ∨ (z 226 = true) ∨ (z 177 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1037 : (z 174 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    : (z 180 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 163 = true) ∨ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 232 = true) ∨ ¬ (z 272 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg0, neg7, neg6] using c1337
  have unit228 : (z 228 = true) := by
    simpa [neg3, unit230] using c1233
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg5, neg3, unit228] using c1187
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg5, neg2, neg1, unit228, neg3, neg12, neg9, neg10, neg11, neg4, neg13] using c2605
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c1134
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c1083
  have unit176 : (z 176 = true) := by
    simpa [neg5, unit178] using c1175
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit230, unit178, neg0] using c1277
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, neg1, neg2] using c1095
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, neg2] using c1042
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c991
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit176, neg12, unit274, unit275, unit225, unit226, neg5] using c2598
  have unit273 : (z 273 = true) := by
    simpa [neg8, unit274] using c892
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit128] using c1217
  have unit223 : (z 223 = true) := by
    simpa [unit275, unit274, unit273] using c945
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit126, unit127] using c1168
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit225] using c984
  have unit124 : (z 124 = true) := by
    simpa [unit125, unit126] using c1117
  have unit174 : (z 174 = true) := by
    simpa [unit226, unit225, unit224] using c1037
  simpa [unit226, unit124, unit174, unit176] using c1080

theorem derive51_2633 (z : ℕ → Bool)
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c585 : (z 267 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true))
    (c2630 : ¬ (z 164 = true) ∨ (z 165 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 162 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    : (z 217 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ (z 267 = true) ∨ (z 215 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit219 : (z 219 = true) := by
    simpa [neg8, neg0] using c683
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg9, neg10, neg0] using c585
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, neg3, neg4, neg5, neg6, neg11] using c2630
  have unit166 : (z 166 = true) := by
    simpa [unit165, unit164] using c575
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg7, unit219, neg2] using c788
  have unit168 : (z 168 = true) := by
    simpa [neg8, unit219, neg1] using c736
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit219] using c732
  simpa [unit167, unit166, unit168] using c676

theorem derive51_2634 (z : ℕ → Bool)
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2626 : (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 309 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1727 : (z 239 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 137 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2608 : (z 145 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ (z 140 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ (z 143 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 308 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2617 : ¬ (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 186 = true) ∨ (z 137 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c2624 : ¬ (z 177 = true) ∨ (z 284 = true) ∨ (z 285 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 236 = true) ∨ (z 186 = true) ∨ (z 137 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2631 : (z 179 = true) ∨ ¬ (z 163 = true) ∨ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 282 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2632 : (z 180 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 163 = true) ∨ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 232 = true) ∨ ¬ (z 272 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true))
    (c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c993 : (z 308 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c945 : (z 223 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c839 : (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 222 = true))
    (c2633 : (z 217 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ (z 267 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    : (z 187 = true) ∨ (z 143 = true) ∨ (z 218 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 239 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29⟩
  have unit160 : (z 160 = true) := by
    simpa [neg7, neg8] using c275
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg6, unit160, neg7, neg9] using c2628
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit162, neg6, neg5] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, neg5] using c484
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, neg4, neg3] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, neg3] using c592
  have unit269 : (z 269 = true) := by
    simpa [neg3, neg4, neg5, neg6, unit160, neg29] using c2626
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg2, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg17, neg15] using c2318
  have unit151 : (z 151 = true) := by
    simpa [unit150, neg17] using c2367
  have unit100 : (z 100 = true) := by
    simpa [unit150, unit151, neg16] using c2420
  have unit237 : (z 237 = true) := by
    simpa [neg24, neg26] using c1683
  have unit137 : ¬ (z 137 = true) := by
    simpa [neg26, neg0, neg25] using c1727
  have unit188 : (z 188 = true) := by
    simpa [neg0, neg25] using c1725
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg0, unit188] using c1676
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg25, unit188] using c1776
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit186, neg24, unit237] using c1637
  have unit185 : (z 185 = true) := by
    simpa [unit186, neg0] using c1625
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg23, unit190, neg22] using c1877
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c1584
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, neg21, neg20] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, neg20] using c1492
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit145 : (z 145 = true) := by
    simpa [unit283, unit284, unit235, unit140, unit185, unit236, unit186, unit137, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg19, neg28] using c2608
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg19, unit145] using c2168
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg18, unit147, neg17] using c2269
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit284, unit234, unit235, unit185] using c2616
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c1291
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit235, unit185, unit186, unit137] using c2617
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit183, unit235, unit234] using c1487
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit284, unit285, unit235, unit185, unit236, unit186, unit137, neg3, neg4, neg5, neg6, unit160, neg27, neg28, neg29] using c2624
  have unit99 : (z 99 = true) := by
    simpa [unit97, unit100] using c2629
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit151, unit99] using c2416
  have unit102 : (z 102 = true) := by
    simpa [unit101, neg16, unit100] using c2466
  have unit52 : (z 52 = true) := by
    simpa [unit102, neg14, unit101] using c2516
  have unit53 : (z 53 = true) := by
    simpa [unit52, neg13, unit102] using c12
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg12, unit52] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg11, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg10, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg9, unit55] using c216
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg8, unit56, neg10] using c222
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg7, unit57, neg9] using c272
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, neg7, unit160] using c328
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit179 : (z 179 = true) := by
    simpa [unit163, unit177, unit231, unit282, unit232, unit283, unit268, unit216, unit215, unit269, neg28] using c2631
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit281, unit179, unit231] using c1288
  have unit277 : (z 277 = true) := by
    simpa [unit282, unit229, unit283] using c2615
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  have unit180 : (z 180 = true) := by
    simpa [unit278, unit277, unit229, unit163, unit177, unit231, unit232, unit272, unit268, unit216, unit215, unit269, neg28] using c2632
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit232, unit180] using c1335
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit229, unit230] using c1234
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit230, unit180] using c1281
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit229] using c1183
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c1176
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit176, unit228, unit227] using c1137
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c1084
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit226, unit278, unit277] using c1095
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c1033
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c1042
  have unit274 : (z 274 = true) := by
    simpa [neg28, unit276, unit224] using c993
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit274] using c892
  have unit223 : (z 223 = true) := by
    simpa [unit275, unit274, unit273] using c945
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit272, unit273] using c844
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit223] using c884
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit272, unit222] using c839
  have unit217 : (z 217 = true) := by
    simpa [unit220, unit221, unit163, unit110, unit109, unit57, unit271, neg2, unit267, unit215, unit162] using c2633
  have unit165 : (z 165 = true) := by
    simpa [unit215, unit216, unit217] using c586
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit165] using c526
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit215, unit163, unit165] using c530
  have unit112 : (z 112 = true) := by
    simpa [unit162, unit163, unit164] using c478
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit163] using c474
  simpa [unit111, unit110, unit112] using c418

theorem derive51_2635 (z : ℕ → Bool)
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    : ¬ (z 165 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 163 = true) ∨ (z 215 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit164 : (z 164 = true) := by
    simpa [neg2, neg0] using c526
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg3, neg2, neg0] using c530
  have unit112 : (z 112 = true) := by
    simpa [neg4, neg2, unit164] using c478
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, neg2] using c474
  simpa [unit111, neg1, unit112] using c418

theorem derive51_2636 (z : ℕ → Bool)
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c788 : (z 271 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg0, neg5, neg4] using c586
  have unit219 : (z 219 = true) := by
    simpa [neg3, unit217] using c683
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg2, unit219, neg1] using c788
  have unit220 : (z 220 = true) := by
    simpa [unit219, neg1] using c784
  have unit168 : (z 168 = true) := by
    simpa [neg3, unit219, unit220] using c736
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit219] using c732
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c676
  simpa [unit166, neg0, unit167] using c625

theorem derive51_2637 (z : ℕ → Bool)
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c530 : (z 215 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2635 : ¬ (z 165 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 163 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c474 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 111 = true))
    : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit164 : (z 164 = true) := by
    simpa [neg1, neg0] using c526
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg3, neg1, neg0] using c530
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg0, neg1, neg3, neg4] using c2635
  have unit112 : (z 112 = true) := by
    simpa [neg4, neg1, unit164] using c478
  have unit111 : (z 111 = true) := by
    simpa [unit110, neg2] using c367
  simpa [unit113, unit112, neg1, unit111] using c474

theorem derive51_2638 (z : ℕ → Bool)
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c271 : (z 57 = true) ∨ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    : ¬ (z 108 = true) ∨ (z 109 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 100 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit56 : ¬ (z 56 = true) := by
    simpa [neg2, neg4, neg0] using c222
  have unit57 : (z 57 = true) := by
    simpa [neg1, neg0, neg3] using c271
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit56, unit57] using c210
  have unit54 : (z 54 = true) := by
    simpa [unit55, unit56] using c159
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit55, unit54, neg5] using c116
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit53, unit54] using c58
  have unit102 : (z 102 = true) := by
    simpa [unit52, unit53] using c5
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit52, unit102, neg6] using c2516
  simpa [unit101, neg7, unit102] using c2460

theorem derive51_2639 (z : ℕ → Bool)
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c680 : (z 218 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    : ¬ (z 168 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 166 = true) ∨ (z 165 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit167 : (z 167 = true) := by
    simpa [neg2, neg0] using c676
  have unit116 : ¬ (z 116 = true) := by
    simpa [neg4, neg2, neg0] using c680
  have unit115 : (z 115 = true) := by
    simpa [neg3, neg2, unit167] using c628
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit116, unit115, neg2] using c624
  simpa [unit114, neg1, unit115] using c568

theorem derive51_2640 (z : ℕ → Bool)
    (c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c520 : (z 62 = true) ∨ (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 114 = true))
    (c516 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 61 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    : ¬ (z 115 = true) ∨ (z 59 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg4, neg2, neg0] using c572
  have unit114 : (z 114 = true) := by
    simpa [neg2, neg0] using c568
  have unit62 : (z 62 = true) := by
    simpa [neg3, neg2, unit114] using c520
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, neg2] using c516
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c460
  simpa [unit60, neg1, unit61] using c409

theorem derive51_2641 (z : ℕ → Bool)
    (c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    : (z 137 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg0, neg5, neg2] using c1729
  have unit190 : (z 190 = true) := by
    simpa [neg5, unit188] using c1775
  have unit136 : (z 136 = true) := by
    simpa [unit188, neg2, neg1] using c1679
  have unit140 : (z 140 = true) := by
    simpa [neg4, neg3, unit190] using c1879
  have unit139 : (z 139 = true) := by
    simpa [neg5, unit190, neg3] using c1828
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg0, unit136] using c1718
  simpa [unit138, unit139, unit190, unit140] using c1823

theorem derive51_2642 (z : ℕ → Bool)
    (c2641 : (z 137 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ (z 189 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1772 : (z 189 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1815 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 89 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1921 : (z 90 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c2119 : (z 196 = true) ∨ (z 144 = true) ∨ (z 146 = true) ∨ ¬ (z 94 = true))
    : (z 188 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 192 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit137 : (z 137 = true) := by
    simpa [neg1, neg2, neg3, neg7, neg8] using c2641
  have unit190 : (z 190 = true) := by
    simpa [neg8, neg0] using c1775
  have unit136 : (z 136 = true) := by
    simpa [neg0, neg2, neg1] using c1679
  have unit140 : (z 140 = true) := by
    simpa [neg7, neg3, unit190] using c1879
  have unit139 : (z 139 = true) := by
    simpa [neg8, unit190, neg3] using c1828
  have unit141 : (z 141 = true) := by
    simpa [unit140, neg3, unit139] using c1874
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit87 : ¬ (z 87 = true) := by
    simpa [neg8, unit137, unit139] using c1772
  have unit86 : ¬ (z 86 = true) := by
    simpa [neg0, unit136, unit138] using c1722
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit86] using c1759
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, unit139] using c1815
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit89, unit88] using c1860
  have unit91 : (z 91 = true) := by
    simpa [unit90, unit89] using c1909
  have unit142 : (z 142 = true) := by
    simpa [unit90, unit141, unit140] using c1921
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit90, unit91, unit142] using c1965
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg4, unit142] using c2018
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit92, unit91] using c2010
  have unit94 : (z 94 = true) := by
    simpa [unit93, unit92] using c2059
  simpa [neg6, unit144, neg5, unit94] using c2119

theorem derive51_2643 (z : ℕ → Bool)
    (c2641 : (z 137 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ (z 189 = true))
    (c2642 : (z 188 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 192 = true) ∨ (z 189 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit137 : (z 137 = true) := by
    simpa [neg0, neg1, neg2, neg6, neg9] using c2641
  have unit188 : (z 188 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg9] using c2642
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg9, unit188] using c1776
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg8, neg0, unit188] using c1680
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg7, unit190, neg6] using c1877
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit188] using c1723
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1768
  simpa [unit139, unit138, unit140] using c1817

theorem derive51_2644 (z : ℕ → Bool)
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2631 : (z 179 = true) ∨ ¬ (z 163 = true) ∨ (z 177 = true) ∨ ¬ (z 231 = true) ∨ (z 282 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1245 : (z 229 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1137 : (z 176 = true) ∨ (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 226 = true))
    : (z 177 = true) ∨ (z 282 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg1, neg5] using c1342
  have unit280 : (z 280 = true) := by
    simpa [unit281, neg1] using c1291
  have unit179 : (z 179 = true) := by
    simpa [neg7, neg0, neg3, neg1, neg4, neg5, neg8, neg9, neg10, neg11, neg12] using c2631
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit281, unit179, neg3] using c1288
  have unit180 : (z 180 = true) := by
    simpa [unit179, neg2] using c1326
  have unit277 : (z 277 = true) := by
    simpa [neg1, unit229, neg5] using c2615
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit229, unit281, unit280] using c1245
  have unit230 : (z 230 = true) := by
    simpa [neg1, neg4, unit180] using c1335
  have unit276 : (z 276 = true) := by
    simpa [neg6, unit277] using c1042
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c1192
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit229, unit230] using c1234
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit230, unit180] using c1281
  have unit226 : (z 226 = true) := by
    simpa [unit278, unit277, unit276] using c1095
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit229] using c1183
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg0, unit178] using c1176
  simpa [unit176, unit228, unit227, unit226] using c1137

theorem derive51_2645 (z : ℕ → Bool)
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2570 : (z 220 = true) ∨ (z 218 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true) ∨ (z 274 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit222 : (z 222 = true) := by
    simpa [neg3, neg1] using c833
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg1, neg5, neg3, neg4, neg0, neg2] using c2570
  simpa [unit223, unit222, neg0] using c934

theorem derive51_2646 (z : ℕ → Bool)
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2644 : (z 177 = true) ∨ (z 282 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    : (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ (z 277 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 184 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg0, neg4, neg1] using c1487
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg0, neg8] using c1476
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, neg1] using c1434
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit181 : (z 181 = true) := by
    simpa [unit182, neg0] using c1425
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg3, neg2] using c1395
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, neg2] using c1342
  have unit177 : (z 177 = true) := by
    simpa [unit282, unit181, unit231, unit232, neg2, neg6, neg7, neg9, neg10, neg11, neg12, neg13] using c2644
  have unit229 : (z 229 = true) := by
    simpa [unit282, neg5, neg2] using c2615
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit281, unit229, unit231] using c1288
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit229, unit177] using c1232
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit231, unit181] using c1331
  simpa [unit179, unit178, unit180] using c1275

theorem derive51_2647 (z : ℕ → Bool)
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c2646 : (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ (z 277 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 184 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ (z 308 = true))
    (c1485 : (z 285 = true) ∨ (z 233 = true) ∨ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    : (z 235 = true) ∨ (z 277 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 185 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg0, neg12, neg11] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, neg11] using c1492
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit234 : (z 234 = true) := by
    simpa [neg0, neg5] using c1533
  have unit183 : (z 183 = true) := by
    simpa [unit234, unit283, unit284, neg0, neg1, neg2, neg3, neg4, neg7, neg8, neg9, neg10, neg13] using c2646
  have unit233 : (z 233 = true) := by
    simpa [unit285, neg0, unit183] using c1485
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit234, neg4] using c1481
  have unit133 : (z 133 = true) := by
    simpa [neg6, neg4, unit183] using c1529
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit233, unit183] using c1431
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit284, unit182, unit234] using c1438
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit229 : (z 229 = true) := by
    simpa [unit282, neg1, unit283] using c2615
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit179 : (z 179 = true) := by
    simpa [unit231, unit230, unit229] using c1287
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit231, unit179, unit181] using c1330
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c1326
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit232, unit180, unit182] using c1380
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c1367
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit182] using c1423
  simpa [unit132, unit131, unit133] using c1468

theorem derive51_2648 (z : ℕ → Bool)
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c477 : (z 214 = true) ∨ (z 162 = true) ∨ (z 164 = true) ∨ ¬ (z 112 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c680 : (z 218 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2639 : ¬ (z 168 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 166 = true) ∨ (z 165 = true) ∨ (z 218 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true))
    : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit166 : (z 166 = true) := by
    simpa [neg2, neg0] using c575
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg4, neg5, neg0] using c477
  have unit167 : (z 167 = true) := by
    simpa [unit166, neg1] using c676
  have unit116 : ¬ (z 116 = true) := by
    simpa [neg3, unit166, neg1] using c680
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg1, unit166, neg2, neg3] using c2639
  have unit115 : (z 115 = true) := by
    simpa [neg2, unit166, unit167] using c628
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  simpa [unit116, unit115, unit166, unit114] using c624

theorem derive51_2649 (z : ℕ → Bool)
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2647 : (z 235 = true) ∨ (z 277 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 185 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 308 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    : (z 161 = true) ∨ (z 235 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 185 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg5, neg6, neg10] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, neg10] using c742
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit216 : (z 216 = true) := by
    simpa [neg7, neg8] using c533
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg11, neg12, neg0] using c327
  have unit163 : (z 163 = true) := by
    simpa [neg9, neg0] using c425
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit109, neg7, neg9] using c2637
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg7, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, neg5, unit216, neg7] using c2636
  have unit219 : (z 219 = true) := by
    simpa [neg5, unit217] using c683
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit277 : (z 277 = true) := by
    simpa [neg1, unit275, unit163, neg2, neg3, neg4, neg6, unit216, neg7, neg10, neg13, neg14, neg15] using c2647
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit277] using c1042
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit275, unit276] using c994
  have unit220 : (z 220 = true) := by
    simpa [unit224, unit274, unit221, unit270, neg5] using c2645
  have unit168 : (z 168 = true) := by
    simpa [neg5, unit219, unit220] using c736
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit169 : (z 169 = true) := by
    simpa [unit221, unit220, unit219] using c787
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit172 : (z 172 = true) := by
    simpa [unit222, unit223, unit224] using c936
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit172] using c876
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit222, unit170, unit172] using c880
  have unit164 : (z 164 = true) := by
    simpa [unit168, unit165, neg5, neg8, neg9] using c2648
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit219, unit169] using c731
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit221, unit169, unit171] using c830
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c817
  have unit116 : (z 116 = true) := by
    simpa [unit166, unit167, unit168] using c678
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit169] using c774
  simpa [unit117, unit116, unit118] using c718

theorem derive51_2650 (z : ℕ → Bool)
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg0, neg1] using c2360
  have unit97 : (z 97 = true) := by
    simpa [neg0, neg1] using c2629
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, neg2] using c2266
  have unit147 : (z 147 = true) := by
    simpa [neg4, neg3, unit97] using c2269
  simpa [unit96, neg5, unit147, neg2] using c2220

theorem derive51_2651 (z : ℕ → Bool)
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c2649 : (z 161 = true) ∨ (z 235 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 185 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 308 = true))
    : (z 186 = true) ∨ (z 185 = true) ∨ (z 161 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, neg14, neg13] using c1637
  have unit184 : (z 184 = true) := by
    simpa [neg1, neg0] using c1575
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, neg13] using c1584
  simpa [neg2, unit235, unit184, unit236, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg15] using c2649

theorem derive51_2652 (z : ℕ → Bool)
    (c2651 : (z 186 = true) ∨ (z 185 = true) ∨ (z 161 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 308 = true))
    (c1631 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 187 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    : (z 185 = true) ∨ (z 161 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg15] using c2651
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit186, neg12] using c1631
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg14] using c1725
  simpa [unit187, unit186, unit188] using c1676

theorem derive51_2653 (z : ℕ → Bool)
    (c1729 : (z 137 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    : ¬ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit137 : (z 137 = true) := by
    simpa [neg6, neg0, neg1] using c1729
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg6, neg0] using c1776
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg5, neg2, neg0] using c1680
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg4, unit190, neg3] using c1877
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, neg0] using c1723
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1768
  simpa [unit139, unit138, unit140] using c1817

theorem derive51_2654 (z : ℕ → Bool)
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1379 : (z 130 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 135 = true) ∨ ¬ (z 136 = true) ∨ (z 234 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 277 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit233 : (z 233 = true) := by
    simpa [neg2, neg7] using c1483
  have unit134 : (z 134 = true) := by
    simpa [neg0, neg4, neg1] using c1623
  have unit133 : (z 133 = true) := by
    simpa [unit134, neg8, neg0] using c1573
  have unit132 : (z 132 = true) := by
    simpa [unit133, neg3, unit134] using c1523
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg7, unit133, neg8] using c1530
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg2, unit132, neg3] using c1480
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, neg2, unit233] using c1437
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, neg6, neg5] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit229 : (z 229 = true) := by
    simpa [unit282, neg9, neg5] using c2615
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit179 : (z 179 = true) := by
    simpa [unit231, unit230, unit229] using c1287
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit231, unit179, unit181] using c1330
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c1326
  have unit130 : (z 130 = true) := by
    simpa [unit182, unit181, unit180] using c1379
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit132] using c1418
  simpa [unit129, unit130, unit181, unit131] using c1373

theorem derive51_2655 (z : ℕ → Bool)
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c2653 : ¬ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c2654 : ¬ (z 135 = true) ∨ ¬ (z 136 = true) ∨ (z 234 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 277 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c2641 : (z 137 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ (z 189 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 277 = true) ∨ (z 192 = true) ∨ (z 288 = true) ∨ ¬ (z 237 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit236 : (z 236 = true) := by
    simpa [neg7, neg10, neg0] using c1635
  have unit187 : (z 187 = true) := by
    simpa [neg0, neg8, neg4] using c1632
  have unit184 : (z 184 = true) := by
    simpa [neg4, unit236, neg0] using c1581
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg3, unit236] using c1534
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, neg0, neg6, neg9, neg10, neg11] using c2653
  have unit136 : (z 136 = true) := by
    simpa [unit188, unit187, neg0] using c1679
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit234, unit184, neg0, neg1, neg2, neg3, neg4, neg5] using c2654
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit187] using c1673
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit137, neg0, unit187, neg6, neg11] using c2641
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1718
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg12, neg11, unit191] using c1827
  simpa [unit138, unit137, unit139] using c1767

theorem derive51_2656 (z : ℕ → Bool)
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1783 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2589 : (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 198 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2626 : (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 309 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2650 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c2630 : ¬ (z 164 = true) ∨ (z 165 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 110 = true) ∨ (z 109 = true) ∨ ¬ (z 57 = true) ∨ (z 162 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2652 : (z 185 = true) ∨ (z 161 = true) ∨ (z 218 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ ¬ (z 269 = true) ∨ (z 211 = true) ∨ (z 159 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 308 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2655 : ¬ (z 186 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true) ∨ (z 277 = true) ∨ (z 192 = true) ∨ (z 288 = true) ∨ ¬ (z 237 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 241 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c2634 : (z 187 = true) ∨ (z 143 = true) ∨ (z 218 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ (z 159 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true) ∨ (z 239 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    : (z 196 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ (z 195 = true) ∨ (z 245 = true) ∨ (z 287 = true) ∨ (z 192 = true) ∨ (z 288 = true) ∨ (z 189 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit286 : (z 286 = true) := by
    simpa [neg7, neg9] using c1591
  have unit240 : (z 240 = true) := by
    simpa [neg11, neg12] using c1783
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg11, unit240] using c1734
  have unit237 : (z 237 = true) := by
    simpa [unit238, neg11] using c1683
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg12, unit240] using c1834
  have unit197 : (z 197 = true) := by
    simpa [neg0, neg5] using c2125
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg4, neg0, neg3] using c2177
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg3, unit197] using c2226
  have unit200 : (z 200 = true) := by
    simpa [unit199, neg3] using c2275
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg2, unit199, neg1] using c2327
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg1, unit200] using c2376
  have unit203 : (z 203 = true) := by
    simpa [unit202, neg1] using c2425
  have unit152 : (z 152 = true) := by
    simpa [unit202, unit203, neg13] using c2478
  have unit154 : (z 154 = true) := by
    simpa [neg13, neg18, unit203] using c2532
  have unit155 : (z 155 = true) := by
    simpa [unit154, neg20, neg13] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg19, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, neg17, unit155] using c132
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg21, unit156, neg19] using c138
  have unit210 : (z 210 = true) := by
    simpa [neg16, unit208] using c233
  have unit148 : (z 148 = true) := by
    simpa [unit152, unit202, unit149, unit146, neg3] using c2589
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit149, unit148] using c2318
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit149] using c2367
  have unit100 : (z 100 = true) := by
    simpa [unit150, unit151, unit152] using c2420
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit203, unit151] using c2474
  have unit103 : (z 103 = true) := by
    simpa [unit153, neg13, unit152] using c2524
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit208, unit106, unit156] using c180
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg16, unit107, unit157] using c230
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit159, neg16, unit210] using c286
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg15, unit160, unit210] using c338
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, neg15, neg14] using c394
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg14] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit269 : (z 269 = true) := by
    simpa [unit266, unit265, unit213, unit212, unit160, neg24] using c2626
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit212, unit160, unit159, unit107] using c2628
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit162, unit212, unit213] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, unit215, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit148, unit149, unit199, unit146] using c2650
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit151, unit99] using c2416
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit152, unit100] using c2466
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit153, unit101] using c2516
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit103, unit102] using c12
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit104, unit52] using c64
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit105, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit106, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit107, unit55] using c216
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit158, unit56, unit106] using c222
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit159, unit57, unit107] using c272
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, unit159, unit160] using c328
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit161] using c425
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit109, unit215, unit162] using c2637
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, unit215, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, unit215] using c2636
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit163, unit110, unit109, unit57, unit162] using c2630
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, unit271, unit272] using c844
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit164, unit165, unit218, unit214, unit162] using c2648
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, unit218, unit219] using c736
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit220, unit274, unit221, unit270, unit218] using c2645
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit185 : (z 185 = true) := by
    simpa [unit161, unit218, unit268, unit215, unit214, unit162, unit269, unit211, unit159, unit286, neg7, unit237, unit238, neg10, neg23] using c2652
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg7, unit185, unit237] using c1588
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, neg7, unit286] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit283, unit284, unit235, unit185, unit277, neg8, neg9, unit237, unit242, unit238, neg10, neg12] using c2655
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c1626
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg10] using c1725
  have unit143 : (z 143 = true) := by
    simpa [unit187, unit218, unit266, unit265, unit213, unit212, unit159, unit158, unit107, unit106, unit105, unit104, unit103, unit153, unit148, unit152, unit149, unit199, unit146, unit286, neg7, neg8, unit242, unit238, neg10, neg11, neg22, neg23, neg24] using c2634
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg10, unit188] using c1776
  have unit193 : (z 193 = true) := by
    simpa [neg6, neg5, unit143] using c2027
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg10] using c1825
  simpa [neg8, unit191, unit193] using c1926

theorem derive51_2657 (z : ℕ → Bool)
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2637 : ¬ (z 165 = true) ∨ ¬ (z 163 = true) ∨ (z 109 = true) ∨ (z 215 = true) ∨ (z 162 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c524 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 112 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    : (z 161 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit272 : (z 272 = true) := by
    simpa [neg1, neg2] using c791
  have unit213 : (z 213 = true) := by
    simpa [neg5, neg7] using c483
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg6, neg5, unit213] using c437
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit216 : (z 216 = true) := by
    simpa [neg7, neg5] using c533
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit211, neg4, neg0] using c327
  have unit163 : (z 163 = true) := by
    simpa [neg6, neg0] using c425
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit109, neg7, neg6] using c2637
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, neg7, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, neg1, neg3, unit216, neg7] using c2636
  have unit219 : (z 219 = true) := by
    simpa [neg3, unit217] using c683
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit221, neg1, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit276 : (z 276 = true) := by
    simpa [unit275, neg8] using c1042
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit275, unit276] using c994
  have unit220 : (z 220 = true) := by
    simpa [unit224, unit274, unit221, neg2, neg3] using c2645
  have unit168 : (z 168 = true) := by
    simpa [neg3, unit219, unit220] using c736
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit169 : (z 169 = true) := by
    simpa [unit221, unit220, unit219] using c787
  have unit164 : (z 164 = true) := by
    simpa [unit168, unit165, neg3, neg5, neg6] using c2648
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit172 : (z 172 = true) := by
    simpa [unit222, unit223, unit224] using c936
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit219, unit169] using c731
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit112 : (z 112 = true) := by
    simpa [neg6, unit163, unit164] using c478
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit113 : (z 113 = true) := by
    simpa [unit165, unit164, unit163] using c529
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit172] using c876
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit222, unit170, unit172] using c880
  have unit116 : (z 116 = true) := by
    simpa [unit166, unit167, unit168] using c678
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit164, unit112] using c524
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit221, unit169, unit171] using c830
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit116] using c618
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c817
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit167, unit115] using c674
  simpa [unit119, unit118, unit169, unit117] using c774

theorem derive51_2658 (z : ℕ → Bool)
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c377 : (z 212 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 110 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true))
    : (z 109 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 212 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg0, neg4, neg1] using c328
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg5, unit160, neg6] using c377
  have unit158 : (z 158 = true) := by
    simpa [neg4, unit160] using c275
  have unit108 : (z 108 = true) := by
    simpa [neg0, unit110] using c317
  have unit157 : (z 157 = true) := by
    simpa [neg2, unit158] using c176
  have unit106 : ¬ (z 106 = true) := by
    simpa [neg3, neg2, unit158] using c180
  have unit107 : (z 107 = true) := by
    simpa [neg4, unit158, unit157] using c229
  simpa [unit106, unit107, unit158, unit108] using c223

theorem derive51_2659 (z : ℕ → Bool)
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit157 : (z 157 = true) := by
    simpa [neg2, neg0] using c176
  have unit106 : ¬ (z 106 = true) := by
    simpa [neg3, neg2, neg0] using c180
  have unit107 : (z 107 = true) := by
    simpa [neg4, neg0, unit157] using c229
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit106, unit107, neg0] using c223
  simpa [unit108, unit107, neg1] using c268

theorem derive51_2660 (z : ℕ → Bool)
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2657 : (z 161 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true))
    (c2658 : (z 109 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 212 = true) ∨ (z 162 = true))
    (c2659 : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2650 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 199 = true) ∨ (z 146 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c2070 : (z 93 = true) ∨ (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true))
    (c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true))
    : (z 214 = true) ∨ (z 162 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true) ∨ (z 142 = true) ∨ ¬ (z 196 = true) ∨ (z 201 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit263 : (z 263 = true) := by
    simpa [neg11, neg12] using c341
  have unit216 : (z 216 = true) := by
    simpa [neg3, neg0] using c533
  have unit213 : (z 213 = true) := by
    simpa [neg0, neg3] using c483
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg1, neg0, unit213] using c437
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, neg11, unit263] using c394
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c333
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg12, neg13, unit211] using c285
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, neg3, neg2, unit264, unit212] using c2627
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg13, unit210] using c234
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, unit265, unit266] using c544
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg14, neg16] using c137
  have unit269 : (z 269 = true) := by
    simpa [neg2, unit267] using c641
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, neg2, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit161 : (z 161 = true) := by
    simpa [unit271, unit270, unit218, unit159, neg0, neg1, neg3, neg4] using c2657
  have unit109 : (z 109 = true) := by
    simpa [unit161, unit156, unit208, unit159, unit212, neg1] using c2658
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit109, unit156, unit208, unit159] using c2659
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c225
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit158] using c275
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg14, unit157] using c131
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit110 : (z 110 = true) := by
    simpa [neg1, unit161, unit160] using c379
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg16, unit156] using c79
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit160, unit110] using c323
  have unit203 : (z 203 = true) := by
    simpa [neg9, neg15, unit154] using c2531
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit108] using c218
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit158, unit106, unit108] using c222
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit157, unit107] using c173
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit159, unit107, unit109] using c272
  have unit55 : (z 55 = true) := by
    simpa [unit56, unit57] using c209
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit156, unit106] using c123
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit56, unit55, unit106] using c166
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit155, unit105] using c71
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit54, unit55] using c110
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit154, unit104] using c19
  have unit52 : (z 52 = true) := by
    simpa [unit53, unit54] using c57
  have unit152 : (z 152 = true) := by
    simpa [unit153, neg9, unit103] using c2523
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit53, unit52, unit103] using c12
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg10, unit152, neg9] using c2480
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit52] using c2510
  have unit200 : (z 200 = true) := by
    simpa [neg7, unit202] using c2375
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit202, unit100, unit152] using c2422
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit151] using c2416
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2360
  have unit97 : (z 97 = true) := by
    simpa [unit99, unit100] using c2629
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit149, neg7, unit200] using c2329
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit147 : (z 147 = true) := by
    simpa [unit199, unit149, unit97] using c2269
  have unit197 : (z 197 = true) := by
    simpa [neg8, unit199] using c2225
  have unit146 : (z 146 = true) := by
    simpa [unit99, unit100, unit148, unit149, unit199] using c2650
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit197, unit147] using c2173
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  have unit144 : (z 144 = true) := by
    simpa [unit145, neg6, unit146] using c2123
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit143 : (z 143 = true) := by
    simpa [unit93, unit144, unit145] using c2070
  simpa [unit92, neg5, unit143, unit144] using c2020

theorem derive51_2661 (z : ℕ → Bool)
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    : ¬ (z 161 = true) ∨ (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg3, neg0] using c426
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit163, neg4, neg2] using c487
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, neg2] using c434
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg1, neg5, unit211] using c286
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg1, unit211, neg0] using c331
  have unit208 : (z 208 = true) := by
    simpa [neg5, unit210] using c233
  have unit158 : (z 158 = true) := by
    simpa [neg1, unit160] using c275
  have unit157 : (z 157 = true) := by
    simpa [neg5, unit208, neg6] using c187
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg8, neg7, unit208] using c138
  simpa [unit156, unit157, unit208, unit158] using c181

theorem derive51_2662 (z : ℕ → Bool)
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 211 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg2, neg7, neg0] using c286
  have unit212 : (z 212 = true) := by
    simpa [neg6, unit210, neg1] using c335
  have unit213 : (z 213 = true) := by
    simpa [unit212, neg5, neg0] using c390
  have unit264 : (z 264 = true) := by
    simpa [neg8, neg6, unit212] using c393
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg4, neg3, unit213] using c490
  simpa [unit265, unit264, neg9, neg5] using c448

theorem derive51_2663 (z : ℕ → Bool)
    (c2661 : ¬ (z 161 = true) ∨ (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2662 : ¬ (z 211 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    : (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit161 : ¬ (z 161 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg6, neg7, neg8, neg9] using c2661
  have unit160 : (z 160 = true) := by
    simpa [unit161, neg2] using c375
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit160, neg0, neg1, neg3, neg4, neg5, neg6, neg10, neg11] using c2662
  have unit210 : (z 210 = true) := by
    simpa [neg6, unit211] using c283
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg5, unit160, unit210] using c338
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  simpa [neg2, unit212, unit213, neg1] using c436

theorem derive51_2664 (z : ℕ → Bool)
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c332 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true))
    : (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 162 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit160 : (z 160 = true) := by
    simpa [neg0, neg3] using c375
  simpa [neg0, unit160, neg1, neg2] using c332

theorem derive51_2665 (z : ℕ → Bool)
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c2660 : (z 214 = true) ∨ (z 162 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true) ∨ (z 142 = true) ∨ ¬ (z 196 = true) ∨ (z 201 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2663 : (z 159 = true) ∨ ¬ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c2664 : (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true) ∨ (z 162 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    : (z 162 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true) ∨ (z 142 = true) ∨ ¬ (z 196 = true) ∨ (z 201 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit263 : (z 263 = true) := by
    simpa [neg10, neg11] using c341
  have unit214 : (z 214 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c2660
  have unit159 : (z 159 = true) := by
    simpa [unit214, neg0, neg2, unit263, neg10, neg12, neg13, neg15, neg16, neg17, neg18] using c2663
  have unit211 : (z 211 = true) := by
    simpa [neg11, neg12, unit159] using c285
  have unit161 : (z 161 = true) := by
    simpa [unit211, unit159, neg0] using c2664
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c326
  have unit110 : (z 110 = true) := by
    simpa [neg0, unit161, unit160] using c379
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg0, unit161, unit160] using c382
  have unit210 : (z 210 = true) := by
    simpa [neg10, unit212, unit160] using c335
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg12, unit210] using c234
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit210, unit160] using c281
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg13, neg15] using c137
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c176
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit208, unit156, unit158] using c180
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg12, unit157, unit159] using c230
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  simpa [unit109, unit108, unit110] using c318

theorem derive51_2666 (z : ℕ → Bool)
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    : ¬ (z 210 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true) ∨ (z 201 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg5, neg0] using c234
  have unit158 : (z 158 = true) := by
    simpa [neg2, neg0, neg1] using c281
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg6, neg8] using c137
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c176
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit208, unit156, unit158] using c180
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg6, unit157] using c131
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg5, unit157, neg2] using c230
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c167
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg8, unit156] using c79
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit156] using c124
  have unit203 : (z 203 = true) := by
    simpa [neg4, neg7, unit154] using c2531
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c66
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, neg4] using c2524
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  have unit202 : (z 202 = true) := by
    simpa [unit152, unit203, neg4] using c2478
  simpa [unit151, neg3, unit202, unit203] using c2428

theorem derive51_2667 (z : ℕ → Bool)
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    : ¬ (z 208 = true) ∨ ¬ (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit157 : (z 157 = true) := by
    simpa [neg2, neg0, neg3] using c187
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg5, neg4, neg0] using c138
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit156, unit157, neg0] using c181
  simpa [unit158, unit157, neg1] using c226

theorem derive51_2669 (z : ℕ → Bool)
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    : ¬ (z 158 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit156 : (z 156 = true) := by
    simpa [neg1, neg8, neg10] using c137
  have unit157 : (z 157 = true) := by
    simpa [unit156, neg0] using c176
  have unit106 : ¬ (z 106 = true) := by
    simpa [neg1, unit156, neg0] using c180
  have unit107 : (z 107 = true) := by
    simpa [neg2, neg0, unit157] using c229
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg8, unit157] using c131
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg10, unit156] using c79
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit203 : (z 203 = true) := by
    simpa [neg6, neg9, unit154] using c2531
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit155] using c72
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg7, unit152, neg6] using c2480
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit203] using c2474
  have unit200 : (z 200 = true) := by
    simpa [neg3, unit202] using c2375
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit199 : (z 199 = true) := by
    simpa [neg4, neg3, unit149] using c2327
  simpa [unit148, neg5, unit199, unit200] using c2278

theorem derive51_2670 (z : ℕ → Bool)
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c2669 : ¬ (z 158 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    : ¬ (z 210 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg8, neg0] using c234
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg1, neg8, neg0] using c286
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, neg0] using c334
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg10, neg12] using c137
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit208, neg1, neg3, neg4, neg5, neg6, neg7, neg10, neg11, neg12] using c2669
  have unit157 : (z 157 = true) := by
    simpa [unit158, neg1] using c225
  have unit160 : (z 160 = true) := by
    simpa [neg1, unit158] using c275
  have unit106 : (z 106 = true) := by
    simpa [unit158, unit157, unit156] using c179
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg10, unit157] using c131
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg2, unit212, unit160, neg1] using c2628
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg12, unit156] using c79
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit157] using c174
  have unit203 : (z 203 = true) := by
    simpa [neg6, neg11, unit154] using c2531
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, unit154] using c20
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c2467
  have unit202 : (z 202 = true) := by
    simpa [unit152, unit203, neg6] using c2478
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg3, unit202] using c2376
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  simpa [neg9, neg5, unit200, unit148] using c2277

theorem derive51_2671 (z : ℕ → Bool)
    (c187 : (z 157 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c126 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit157 : (z 157 = true) := by
    simpa [neg2, neg0, neg3] using c187
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg6, neg4, neg0] using c138
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c126
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c73
  simpa [unit155, unit154, neg5, neg1] using c28

theorem derive51_2672 (z : ℕ → Bool)
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2670 : ¬ (z 210 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2628 : ¬ (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    : ¬ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 157 = true) ∨ (z 241 = true) ∨ (z 244 = true) ∨ (z 293 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit249 : (z 249 = true) := by
    simpa [neg17, neg1] using c2283
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg5, neg16, neg13] using c286
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, neg13] using c334
  have unit203 : (z 203 = true) := by
    simpa [neg14, neg20, neg6] using c2531
  have unit198 : (z 198 = true) := by
    simpa [neg13, neg5, neg0, neg2, neg1, neg14, neg15, neg16, neg17, neg19, neg20, neg21] using c2670
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg0, unit212, neg4, neg5] using c2628
  have unit248 : (z 248 = true) := by
    simpa [neg18, neg17, unit198] using c2235
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, neg3, neg7] using c174
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg11, unit248] using c2134
  have unit197 : (z 197 = true) := by
    simpa [neg11, unit248, unit249] using c2186
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, neg3] using c118
  have unit245 : (z 245 = true) := by
    simpa [unit246, neg11] using c2083
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg12, neg9, unit246] using c2035
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit248, unit198] using c2181
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit249, unit197] using c2232
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg9, unit245] using c1984
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, neg6] using c20
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg10, neg8, unit243] using c1885
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c2467
  have unit202 : (z 202 = true) := by
    simpa [unit152, unit203, neg14] using c2478
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg11, unit145, unit197] using c2130
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit193] using c1974
  have unit192 : (z 192 = true) := by
    simpa [neg9, unit194, unit142] using c1977
  simpa [unit141, unit191, unit192, unit193] using c1928

theorem derive51_2673 (z : ℕ → Bool)
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg0, neg2] using c218
  have unit109 : (z 109 = true) := by
    simpa [unit108, neg0] using c267
  have unit161 : (z 161 = true) := by
    simpa [neg4, neg5, unit109] using c327
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, neg3] using c323
  simpa [unit110, neg1, unit161, neg3] using c379

theorem derive51_2674 (z : ℕ → Bool)
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2280 : (z 250 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2323 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 150 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    : ¬ (z 198 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit248 : (z 248 = true) := by
    simpa [neg7, neg6, neg0] using c2235
  have unit197 : (z 197 = true) := by
    simpa [neg5, unit248, neg3] using c2186
  have unit199 : (z 199 = true) := by
    simpa [neg0, neg3, unit197] using c2232
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg6, neg0, neg1] using c2280
  have unit149 : (z 149 = true) := by
    simpa [neg4, neg1, unit199] using c2329
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit148, unit149, neg1] using c2323
  simpa [unit150, unit149, neg2] using c2368

theorem derive51_2675 (z : ℕ → Bool)
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2323 : (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 150 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2465 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 102 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c2019 : (z 194 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c222 : (z 158 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c328 : (z 109 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c1783 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c2657 : (z 161 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true))
    (c1569 : (z 185 = true) ∨ (z 133 = true) ∨ (z 135 = true) ∨ ¬ (z 83 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1510 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c1520 : (z 82 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true))
    (c1527 : (z 235 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 133 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1470 : (z 81 = true) ∨ (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 133 = true))
    (c1459 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1422 : (z 182 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    : ¬ (z 149 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ ¬ (z 151 = true) ∨ (z 202 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit200 : (z 200 = true) := by
    simpa [neg15, neg4] using c2375
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg18, neg17] using c276
  have unit150 : (z 150 = true) := by
    simpa [neg0, neg3] using c2368
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg15, neg0, neg3] using c2372
  have unit199 : (z 199 = true) := by
    simpa [neg14, neg15, neg0] using c2327
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg4, unit150, neg5] using c2422
  have unit148 : (z 148 = true) := by
    simpa [neg0, unit200, unit150] using c2323
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2359
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg2, unit199] using c2226
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit99] using c2409
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit199, neg0] using c2273
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, neg0] using c2316
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg2] using c2175
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit100, unit101, neg5] using c2465
  have unit146 : (z 146 = true) := by
    simpa [unit96, unit147, unit148] using c2220
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c2209
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit197, unit95, unit147] using c2172
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, neg6] using c63
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg24, neg1] using c2087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit142 : (z 142 = true) := by
    simpa [unit194, unit144, unit92] using c2019
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, unit143] using c2027
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit243 : (z 243 = true) := by
    simpa [neg22, unit245] using c1983
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit192 : (z 192 = true) := by
    simpa [neg22, unit194, unit142] using c1977
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit158, unit56, neg16] using c222
  have unit242 : (z 242 = true) := by
    simpa [neg23, neg22, unit192] using c1935
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, neg7] using c268
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg20, unit242] using c1834
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit109, neg18, neg17] using c328
  have unit239 : (z 239 = true) := by
    simpa [unit240, neg20] using c1783
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg20, unit139, unit191] using c1830
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit161, neg8, neg9, neg10, neg18, neg12, neg13, neg11] using c2657
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit87, unit86, unit137] using c1716
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit188, unit86, unit138] using c1722
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, neg21, neg19] using c1695
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit136, unit188, unit187] using c1679
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg19] using c1642
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit286 : (z 286 = true) := by
    simpa [neg25, unit288, unit236] using c1593
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit84, unit83, unit134] using c1566
  have unit133 : (z 133 = true) := by
    simpa [unit185, unit135, unit83] using c1569
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit82, unit83] using c1510
  have unit132 : (z 132 = true) := by
    simpa [unit82, unit133, unit134] using c1520
  have unit183 : (z 183 = true) := by
    simpa [unit235, unit185, unit133] using c1527
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit283 : (z 283 = true) := by
    simpa [neg25, unit285, unit233] using c1443
  have unit131 : (z 131 = true) := by
    simpa [unit81, unit132, unit133] using c1470
  have unit80 : (z 80 = true) := by
    simpa [unit81, unit82] using c1459
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit234, unit132, unit184] using c1480
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit182, unit80, unit132] using c1422
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, unit234, unit233] using c1437
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit130, unit131] using c1368
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit129, unit181, unit180] using c1329
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit232, unit180] using c1335
  have unit229 : (z 229 = true) := by
    simpa [unit282, unit277, unit283] using c2615
  simpa [unit179, unit231, unit230, unit229] using c1287

theorem derive51_2676 (z : ℕ → Bool)
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c165 : (z 54 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 56 = true))
    : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg0, neg2] using c2460
  have unit52 : (z 52 = true) := by
    simpa [unit102, neg0] using c2509
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, neg3] using c11
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit53] using c109
  simpa [unit54, unit55, neg4, neg1] using c165

theorem derive51_2677 (z : ℕ → Bool)
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2222 : (z 198 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2265 : (z 96 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 98 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    : ¬ (z 146 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit147 : (z 147 = true) := by
    simpa [neg0, neg2] using c2218
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg4, neg0, neg2] using c2222
  have unit97 : (z 97 = true) := by
    simpa [neg3, neg2, unit147] using c2271
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit96, unit97, neg2] using c2265
  simpa [unit98, unit97, neg1] using c2310

theorem derive51_2678 (z : ℕ → Bool)
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1980 : (z 244 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2071 : (z 93 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1872 : (z 191 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c2656 : (z 196 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ (z 195 = true) ∨ (z 245 = true) ∨ (z 287 = true) ∨ (z 192 = true) ∨ (z 288 = true) ∨ (z 189 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 142 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 144 = true) ∨ (z 145 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit243 : (z 243 = true) := by
    simpa [neg14, neg4] using c1983
  have unit194 : (z 194 = true) := by
    simpa [neg5, neg6] using c2075
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg14, neg0, unit194] using c1980
  have unit143 : (z 143 = true) := by
    simpa [neg0, neg2] using c2018
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, neg14, unit243] using c1937
  have unit193 : (z 193 = true) := by
    simpa [neg4, neg5, unit143] using c2027
  have unit93 : (z 93 = true) := by
    simpa [neg3, neg2, unit143] using c2071
  have unit141 : (z 141 = true) := by
    simpa [neg0, unit193, unit143] using c1973
  have unit240 : (z 240 = true) := by
    simpa [neg12, unit242] using c1833
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit94 : (z 94 = true) := by
    simpa [unit93, neg1] using c2110
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit92 : (z 92 = true) := by
    simpa [unit93, neg2, unit94] using c2065
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit90 : (z 90 = true) := by
    simpa [unit91, neg0, unit92] using c1965
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit141, unit91] using c1915
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit191, unit89, unit141] using c1872
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit139, unit191, unit190] using c1829
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, neg12, unit240] using c1787
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, neg13, neg11] using c1695
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg11] using c1642
  simpa [neg6, neg10, neg9, neg8, neg7, neg5, neg4, unit287, unit192, unit288, unit189, unit239, neg12, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26] using c2656

theorem derive51_2679 (z : ℕ → Bool)
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c2656 : (z 196 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ (z 195 = true) ∨ (z 245 = true) ∨ (z 287 = true) ∨ (z 192 = true) ∨ (z 288 = true) ∨ (z 189 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 189 = true) ∨ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 240 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg0, neg12, neg3] using c1787
  simpa [neg7, neg11, neg10, neg9, neg8, neg6, neg5, neg1, neg4, neg2, neg0, unit239, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c2656

theorem derive51_2680 (z : ℕ → Bool)
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 189 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ ¬ (z 141 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit139 : ¬ (z 139 = true) := by
    simpa [neg4, neg0, neg1] using c1830
  have unit190 : (z 190 = true) := by
    simpa [neg0, neg1] using c1826
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, neg1, neg3] using c1873
  simpa [unit140, neg2, neg1, unit190] using c1879

theorem derive51_2681 (z : ℕ → Bool)
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true))
    (c2678 : ¬ (z 142 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 144 = true) ∨ (z 145 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c2680 : ¬ (z 189 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ ¬ (z 141 = true) ∨ (z 241 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c2679 : (z 189 = true) ∨ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 240 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : ¬ (z 147 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit243 : (z 243 = true) := by
    simpa [neg14, neg1] using c1983
  have unit194 : (z 194 = true) := by
    simpa [neg2, neg3] using c2075
  have unit97 : (z 97 = true) := by
    simpa [neg6, neg5, neg0] using c2271
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg4, neg0] using c2168
  have unit96 : (z 96 = true) := by
    simpa [neg4, neg0, neg5] using c2220
  have unit144 : (z 144 = true) := by
    simpa [unit145, neg4] using c2117
  have unit95 : (z 95 = true) := by
    simpa [unit96, neg0, unit97] using c2215
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit95, unit144, unit145, neg1, neg2, neg3, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26] using c2678
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit194, unit144] using c2023
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit143, neg2, unit194] using c2029
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, neg14, unit243] using c1937
  have unit240 : (z 240 = true) := by
    simpa [neg12, unit242] using c1833
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit191, unit192, unit141, neg12] using c2680
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, neg12, unit240] using c1787
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, neg13, neg11] using c1695
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg11] using c1642
  simpa [unit189, unit287, unit288, unit240, unit192, neg1, neg2, neg3, neg7, neg8, neg9, neg10, neg12, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26] using c2679

theorem derive51_2682 (z : ℕ → Bool)
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c2679 : (z 189 = true) ∨ (z 287 = true) ∨ (z 288 = true) ∨ ¬ (z 240 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ (z 241 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    : (z 189 = true) ∨ ¬ (z 240 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg0, neg11, neg1] using c1787
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, neg1] using c1734
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, neg12, neg10] using c1695
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg10] using c1642
  simpa [neg0, unit287, unit288, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg11, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c2679

theorem derive51_2683 (z : ℕ → Bool)
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2680 : ¬ (z 189 = true) ∨ ¬ (z 191 = true) ∨ (z 192 = true) ∨ ¬ (z 141 = true) ∨ (z 241 = true))
    (c1879 : (z 140 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    : (z 193 = true) ∨ ¬ (z 189 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 241 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit143 : ¬ (z 143 = true) := by
    simpa [neg3, neg0, neg4] using c2027
  have unit191 : (z 191 = true) := by
    simpa [neg2, neg0] using c1925
  have unit190 : (z 190 = true) := by
    simpa [neg1, unit191] using c1826
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg1, unit191, neg2, neg5] using c2680
  have unit140 : (z 140 = true) := by
    simpa [neg2, unit191, unit190] using c1879
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit143] using c1967
  simpa [unit141, unit140, unit142] using c1918

theorem derive51_2684 (z : ℕ → Bool)
    (c2072 : (z 195 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    : ¬ (z 143 = true) ∨ ¬ (z 145 = true) ∨ (z 97 = true) ∨ (z 195 = true) ∨ (z 146 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit93 : ¬ (z 93 = true) := by
    simpa [neg3, neg0, neg1] using c2072
  have unit144 : (z 144 = true) := by
    simpa [neg0, neg1] using c2068
  have unit94 : (z 94 = true) := by
    simpa [neg4, neg1, unit144] using c2121
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit93, unit94, neg1] using c2115
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit95, unit94] using c2160
  simpa [unit96, unit95, neg2] using c2209

theorem derive51_2685 (z : ℕ → Bool)
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2179 : (z 146 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2681 : ¬ (z 147 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2684 : ¬ (z 143 = true) ∨ ¬ (z 145 = true) ∨ (z 97 = true) ∨ (z 195 = true) ∨ (z 146 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2683 : (z 193 = true) ∨ ¬ (z 189 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 241 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c2682 : (z 189 = true) ∨ ¬ (z 240 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 196 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    : (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 199 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit197 : (z 197 = true) := by
    simpa [neg5, neg2] using c2225
  have unit246 : (z 246 = true) := by
    simpa [neg12, neg4] using c2133
  have unit196 : ¬ (z 196 = true) := by
    simpa [neg0, neg5, unit197] using c2179
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c2075
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg12, unit246] using c2087
  have unit243 : (z 243 = true) := by
    simpa [neg11, unit245] using c1983
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit245, unit195, unit196, neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c2681
  have unit97 : ¬ (z 97 = true) := by
    simpa [neg2, unit147, neg3] using c2269
  have unit145 : (z 145 = true) := by
    simpa [neg0, unit147] using c2167
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit97, unit195, neg0] using c2684
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit143, unit195, unit194] using c2029
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit193, unit192, unit245, unit195, neg9] using c2683
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, neg11, unit243] using c1937
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit189, unit192, unit245, unit195, unit196, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c2682
  simpa [neg9, unit240, unit242] using c1833

theorem derive51_2686 (z : ℕ → Bool)
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2626 : (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 309 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2685 : (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 199 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2222 : (z 198 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2677 : ¬ (z 146 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2415 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 101 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2070 : (z 93 = true) ∨ (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c2638 : ¬ (z 108 = true) ∨ (z 109 = true) ∨ (z 158 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 100 = true))
    (c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c327 : (z 211 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 109 = true))
    (c324 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 108 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1920 : (z 90 = true) ∨ (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 142 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c374 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 109 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true))
    (c1783 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1666 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 84 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c586 : (z 165 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2636 : (z 165 = true) ∨ ¬ (z 221 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 216 = true) ∨ (z 215 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1623 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 136 = true))
    (c1610 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c619 : (z 166 = true) ∨ (z 114 = true) ∨ (z 116 = true) ∨ ¬ (z 64 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1570 : (z 83 = true) ∨ (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 135 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1516 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 81 = true))
    (c1522 : (z 184 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1460 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c721 : (z 66 = true) ∨ (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c1409 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true))
    (c1369 : (z 181 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 79 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c821 : (z 68 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1327 : (z 231 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c922 : (z 172 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1239 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 230 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1189 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 229 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    : ¬ (z 148 = true) ∨ (z 199 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true) ∨ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32⟩
  have unit197 : (z 197 = true) := by
    simpa [neg4, neg1] using c2225
  have unit246 : (z 246 = true) := by
    simpa [neg20, neg3] using c2133
  have unit152 : (z 152 = true) := by
    simpa [neg6, neg21, neg7] using c2523
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg21, neg24, neg25, neg27, neg28, neg29] using c2671
  have unit210 : (z 210 = true) := by
    simpa [neg24, unit208] using c233
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg14, neg24, unit210] using c286
  have unit107 : (z 107 = true) := by
    simpa [neg9, neg12, neg13, unit211, neg14] using c2673
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, neg23, neg22] using c394
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, neg22] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit269 : (z 269 = true) := by
    simpa [unit266, unit265, unit213, unit212, neg13, neg32] using c2626
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg9, unit212, unit213] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, unit215, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg14, neg13] using c276
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg2, neg0] using c2318
  have unit100 : (z 100 = true) := by
    simpa [unit150, neg5, unit152] using c2420
  have unit146 : (z 146 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg10, neg11, neg15, neg16, neg17, neg18, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32] using c2685
  have unit196 : (z 196 = true) := by
    simpa [neg3, neg4, unit146] using c2177
  have unit147 : (z 147 = true) := by
    simpa [unit146, neg0] using c2218
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg4, unit146, neg0] using c2222
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit146, neg0, neg2, neg4] using c2677
  have unit97 : (z 97 = true) := by
    simpa [neg2, neg0, unit147] using c2271
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit197, unit147] using c2173
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit99, unit100, neg5] using c2415
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg20, unit145, unit197] using c2130
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, neg7, neg12] using c2676
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg20, unit246] using c2087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit108 : (z 108 = true) := by
    simpa [unit56, unit107, neg12] using c221
  have unit243 : (z 243 = true) := by
    simpa [neg18, unit245] using c1983
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit143 : (z 143 = true) := by
    simpa [unit93, unit144, unit145] using c2070
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit158, unit107, neg12, neg8, neg6, unit100] using c2638
  have unit142 : (z 142 = true) := by
    simpa [unit92, unit143, unit144] using c2020
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit161 : (z 161 = true) := by
    simpa [unit211, neg14, unit109] using c327
  have unit110 : (z 110 = true) := by
    simpa [unit109, neg13, unit108] using c324
  have unit57 : ¬ (z 57 = true) := by
    simpa [neg14, unit107, unit109] using c272
  have unit192 : (z 192 = true) := by
    simpa [neg18, unit194, unit142] using c1977
  have unit140 : (z 140 = true) := by
    simpa [unit90, unit141, unit142] using c1920
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg9, unit161] using c426
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit161, unit109] using c374
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  have unit242 : (z 242 = true) := by
    simpa [neg19, neg18, unit192] using c1935
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit164 : (z 164 = true) := by
    simpa [unit163, neg9] using c475
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, unit58, unit109] using c315
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg16, unit242] using c1834
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg16, unit139, unit191] using c1830
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1709
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c409
  have unit112 : (z 112 = true) := by
    simpa [unit60, unit111, unit110] using c421
  have unit239 : (z 239 = true) := by
    simpa [unit240, neg16] using c1783
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit112] using c465
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit163, unit61, unit111] using c472
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c510
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit113, unit163, unit164] using c528
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, neg17, neg15] using c1695
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit186 : (z 186 = true) := by
    simpa [unit238, unit188, unit136] using c1677
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit187, unit137] using c1673
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit86, unit85, unit136] using c1666
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit165, unit215, unit216] using c586
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit165, unit271, unit218, unit216, unit215] using c2636
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg15] using c1642
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit237, unit135, unit187] using c1630
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit186, unit136] using c1623
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit84, unit85] using c1610
  have unit167 : (z 167 = true) := by
    simpa [unit217, unit165, unit115] using c627
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit116 : (z 116 = true) := by
    simpa [unit166, unit114, unit64] using c619
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit82 : (z 82 = true) := by
    simpa [unit83, unit84] using c1559
  have unit133 : (z 133 = true) := by
    simpa [unit83, unit134, unit135] using c1570
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit117 : (z 117 = true) := by
    simpa [unit65, unit116, unit115] using c671
  have unit168 : (z 168 = true) := by
    simpa [unit218, unit166, unit116] using c677
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit83, unit82, unit133] using c1516
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit184, unit82, unit134] using c1522
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit81, unit82] using c1460
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit118 : (z 118 = true) := by
    simpa [unit66, unit117, unit116] using c721
  have unit220 : (z 220 = true) := by
    simpa [unit270, unit218, unit168] using c735
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit283 : (z 283 = true) := by
    simpa [neg31, unit285, unit233] using c1443
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c1468
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit132, unit184, unit183] using c1479
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit132] using c1417
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit81] using c1409
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, unit234, unit233] using c1437
  have unit180 : (z 180 = true) := by
    simpa [unit232, unit182, unit130] using c1377
  have unit129 : (z 129 = true) := by
    simpa [unit181, unit131, unit79] using c1369
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit120 : (z 120 = true) := by
    simpa [unit68, unit119, unit118] using c821
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit221, unit119, unit169] using c830
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit232, unit180] using c1335
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit222, unit120, unit170] using c880
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  have unit179 : (z 179 = true) := by
    simpa [unit231, unit181, unit129] using c1327
  have unit280 : (z 280 = true) := by
    simpa [neg31, unit282, unit230] using c1293
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit172, unit70, unit120] using c922
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit171] using c925
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit172, unit222, unit223] using c936
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit231, unit179] using c1285
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit122, unit172, unit173] using c978
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit279 : (z 279 = true) := by
    simpa [neg30, unit281, unit229] using c1243
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit280, unit230] using c1239
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit279, unit229] using c1189
  simpa [unit175, unit225, unit226, unit227] using c1086

theorem derive51_2687 (z : ℕ → Bool)
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2626 : (z 269 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 309 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2672 : ¬ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 157 = true) ∨ (z 241 = true) ∨ (z 244 = true) ∨ (z 293 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2627 : ¬ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 215 = true) ∨ (z 268 = true) ∨ (z 264 = true) ∨ (z 212 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2673 : (z 107 = true) ∨ (z 162 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 211 = true) ∨ (z 159 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2674 : ¬ (z 198 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 300 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2675 : ¬ (z 149 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ ¬ (z 151 = true) ∨ (z 202 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true) ∨ (z 271 = true) ∨ (z 270 = true) ∨ (z 218 = true) ∨ (z 215 = true) ∨ (z 214 = true) ∨ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 308 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2686 : ¬ (z 148 = true) ∨ (z 199 = true) ∨ (z 149 = true) ∨ (z 248 = true) ∨ (z 198 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true) ∨ (z 162 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 289 = true) ∨ (z 241 = true) ∨ (z 290 = true) ∨ (z 244 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 263 = true) ∨ (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2589 : (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 198 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2072 : (z 195 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c2665 : (z 162 = true) ∨ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 277 = true) ∨ (z 142 = true) ∨ ¬ (z 196 = true) ∨ (z 201 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ (z 258 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1919 : (z 192 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 90 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1785 : (z 291 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1469 : (z 183 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 81 = true))
    (c1466 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 80 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1425 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1420 : (z 80 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    : (z 201 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit204 : (z 204 = true) := by
    simpa [neg9, neg17, neg19] using c2536
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit204, neg12, neg16, neg18, neg19, neg20] using c2671
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg16, neg18] using c137
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg2, neg1] using c276
  have unit106 : (z 106 = true) := by
    simpa [unit158, neg3, unit156] using c179
  have unit263 : (z 263 = true) := by
    simpa [neg10, neg11] using c341
  have unit210 : (z 210 = true) := by
    simpa [neg12, unit208] using c233
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg12, unit210] using c286
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, neg10, unit263] using c394
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit269 : (z 269 = true) := by
    simpa [unit266, unit265, unit213, unit212, neg1, neg23] using c2626
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg16, neg3] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg18, unit156] using c79
  have unit203 : (z 203 = true) := by
    simpa [unit204, neg17, unit154] using c2531
  have unit292 : (z 292 = true) := by
    simpa [neg5, neg6] using c1891
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg4, unit292] using c1792
  have unit289 : (z 289 = true) := by
    simpa [unit290, neg4] using c1741
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg21, neg4, neg5] using c1843
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg21, neg6, neg8] using c1993
  have unit252 : (z 252 = true) := by
    simpa [neg15, neg9] using c2433
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg0, neg15, unit252] using c2387
  have unit249 : (z 249 = true) := by
    simpa [neg13, unit251] using c2283
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit251, neg0, unit106, neg1, neg2, unit154, neg3, unit241, unit244, neg5, neg7, neg8, unit210, unit204, neg9, neg12, neg13, neg14, neg16, neg17, neg18] using c2672
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit162, unit212, unit213] using c436
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit216, unit215, unit268, unit264, unit212] using c2627
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit107 : (z 107 = true) := by
    simpa [unit162, unit106, neg1, unit211, neg2] using c2673
  have unit105 : (z 105 = true) := by
    simpa [unit106, neg3, unit107] using c173
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit156, unit106] using c123
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit155, unit105] using c71
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit154, unit104] using c19
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit204, unit103] using c2523
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg9, unit152, unit204] using c2480
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit203, unit153] using c2473
  have unit200 : (z 200 = true) := by
    simpa [neg0, unit202] using c2375
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit200, unit151, unit249, neg0, neg7, neg13, neg14] using c2674
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit198, neg13, unit249] using c2237
  have unit246 : (z 246 = true) := by
    simpa [neg7, unit248] using c2133
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit246, unit198, unit151, unit202, unit152, unit104, unit107, unit271, unit270, unit218, unit215, unit214, unit162, unit251, neg0, unit106, neg1, neg2, unit289, unit241, unit290, unit244, neg6, neg7, neg22] using c2675
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit149, neg0, unit200] using c2329
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit199, unit149, unit248, unit198, unit151, unit153, unit103, unit105, unit162, unit251, neg0, unit106, neg1, neg2, unit289, unit241, unit290, unit244, neg6, neg7, unit204, unit263, neg10, neg12, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23] using c2686
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit148] using c2317
  have unit146 : (z 146 = true) := by
    simpa [unit148, unit152, unit202, unit149, unit198] using c2589
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit197, unit147] using c2173
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit202, unit150, unit152] using c2422
  have unit99 : (z 99 = true) := by
    simpa [unit149, unit150, unit151] using c2370
  have unit196 : (z 196 = true) := by
    simpa [unit248, unit198, unit146] using c2177
  have unit96 : (z 96 = true) := by
    simpa [unit148, unit147, unit146] using c2221
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg7, unit145, unit197] using c2130
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg7, unit246] using c2087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit147] using c2216
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit195, unit93, unit145] using c2072
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit162, unit268, unit215, unit142, unit196, neg0, unit198, unit204, neg9, neg10, neg11, neg12, neg16, neg17, neg18, neg20, neg22, neg23] using c2665
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit142, unit194, unit193] using c1979
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, unit244, unit243] using c1937
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit140 : (z 140 = true) := by
    simpa [unit192, unit142, unit90] using c1919
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit192] using c1875
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit189 : (z 189 = true) := by
    simpa [unit241, unit191, unit139] using c1827
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit239 : (z 239 = true) := by
    simpa [neg4, unit241, unit189] using c1785
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit290, unit188, unit240] using c1738
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit238, unit136, unit188] using c1680
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit186, unit84, unit136] using c1622
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit85, unit84, unit135] using c1616
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit237, unit135, unit187] using c1630
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit83, unit84] using c1560
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c1517
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit133, unit185, unit184] using c1529
  have unit81 : (z 81 = true) := by
    simpa [unit82, unit83] using c1509
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit234, unit132, unit184] using c1480
  have unit131 : (z 131 = true) := by
    simpa [unit183, unit133, unit81] using c1469
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit82, unit81, unit132] using c1466
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit283 : (z 283 = true) := by
    simpa [neg22, unit285, unit233] using c1443
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c1425
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, unit234, unit233] using c1437
  have unit130 : (z 130 = true) := by
    simpa [unit80, unit131, unit132] using c1420
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit129 : (z 129 = true) := by
    simpa [unit130, unit181, unit131] using c1373
  have unit229 : (z 229 = true) := by
    simpa [unit282, unit277, unit283] using c2615
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit231, unit129, unit181] using c1330
  simpa [unit179, unit231, unit230, unit229] using c1287

theorem derive51_2688 (z : ℕ → Bool)
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c2687 : (z 201 = true) ∨ ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    : ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit204 : (z 204 = true) := by
    simpa [neg8, neg16, neg18] using c2536
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit204, neg11, neg15, neg17, neg18, neg19] using c2671
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg15, neg17] using c137
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg15, neg2] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg17, unit156] using c79
  have unit203 : (z 203 = true) := by
    simpa [unit204, neg16, unit154] using c2531
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg1, neg0] using c276
  have unit106 : (z 106 = true) := by
    simpa [unit158, neg2, unit156] using c179
  have unit201 : (z 201 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22] using c2687
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit203] using c2426
  have unit151 : ¬ (z 151 = true) := by
    simpa [neg14, unit201, unit203] using c2430
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg8, unit202, unit204] using c2480
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit151] using c2467
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit152, unit153, unit204] using c2523
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit153] using c14
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  simpa [unit104, unit105, unit156, unit106] using c123

theorem derive51_2689 (z : ℕ → Bool)
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c286 : (z 159 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2688 : ¬ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c275 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c180 : (z 208 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c2659 : ¬ (z 158 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2658 : (z 109 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 156 = true) ∨ (z 208 = true) ∨ (z 159 = true) ∨ (z 212 = true) ∨ (z 162 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2670 : ¬ (z 210 = true) ∨ (z 159 = true) ∨ ¬ (z 162 = true) ∨ (z 201 = true) ∨ (z 251 = true) ∨ (z 198 = true) ∨ ¬ (z 204 = true) ∨ (z 254 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    : (z 159 = true) ∨ ¬ (z 157 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 247 = true) ∨ (z 296 = true) ∨ (z 254 = true) ∨ (z 262 = true) ∨ (z 261 = true) ∨ (z 209 = true) ∨ (z 250 = true) ∨ (z 300 = true) ∨ (z 253 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit204 : (z 204 = true) := by
    simpa [neg7, neg15, neg17] using c2536
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit204, neg10, neg14, neg16, neg17, neg18] using c2671
  have unit156 : (z 156 = true) := by
    simpa [unit208, neg14, neg16] using c137
  have unit155 : (z 155 = true) := by
    simpa [unit156, neg14, neg1] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, neg16, unit156] using c79
  have unit203 : (z 203 = true) := by
    simpa [unit204, neg15, unit154] using c2531
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg19, neg4, neg6] using c1993
  have unit210 : (z 210 = true) := by
    simpa [neg10, unit208] using c233
  have unit252 : (z 252 = true) := by
    simpa [neg13, neg7] using c2433
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, neg10, unit210] using c286
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21] using c2688
  have unit161 : (z 161 = true) := by
    simpa [unit160, neg0] using c325
  have unit158 : (z 158 = true) := by
    simpa [neg0, unit160] using c275
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit208, unit156, unit158] using c180
  have unit107 : (z 107 = true) := by
    simpa [neg0, unit158, neg1] using c229
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit158, unit156, unit208, neg0] using c2659
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit162 : (z 162 = true) := by
    simpa [unit109, unit161, unit156, unit208, neg0, unit212] using c2658
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit155] using c72
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg7, unit152, unit204] using c2480
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit203] using c2474
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, unit203] using c2426
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, neg13, unit252] using c2387
  have unit198 : (z 198 = true) := by
    simpa [unit210, neg0, unit162, unit201, unit251, unit204, neg7, neg10, neg11, neg14, neg15, neg16] using c2670
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit200] using c2276
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit249 : (z 249 = true) := by
    simpa [neg11, unit251] using c2283
  have unit248 : (z 248 = true) := by
    simpa [neg12, neg11, unit198] using c2235
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit249, unit199] using c2231
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg5, unit248] using c2134
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit248, unit198] using c2181
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg6, unit244, unit246] using c2035
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit195 : (z 195 = true) := by
    simpa [unit145, unit196, unit197] using c2128
  simpa [unit144, unit194, unit195, unit196] using c2078

theorem derive51_2691 (z : ℕ → Bool)
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg0, neg2] using c2476
  have unit201 : (z 201 = true) := by
    simpa [unit202, neg0] using c2425
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit202, unit201, neg1] using c2382
  have unit251 : (z 251 = true) := by
    simpa [neg5, neg4, unit201] using c2385
  simpa [unit200, neg3, unit251, neg1] using c2336

theorem derive51_2692 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2539 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2430 : (z 253 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2566 : ¬ (z 209 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ (z 259 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c2671 : ¬ (z 208 = true) ∨ ¬ (z 204 = true) ∨ (z 209 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true))
    (c2193 : (z 308 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 248 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2523 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 103 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c179 : (z 106 = true) ∨ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c332 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1947 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 295 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1774 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 137 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1696 : (z 307 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1667 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1624 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 134 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c632 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 165 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c1595 : (z 236 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1578 : (z 134 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c693 : (z 308 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true))
    (c690 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 217 = true))
    (c682 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 166 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1531 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c1488 : (z 285 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    (c1474 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 131 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1428 : (z 131 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c1418 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1378 : (z 130 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c1341 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1335 : (z 282 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c1246 : (z 307 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1188 : (z 279 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 229 = true))
    : (z 254 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit309 : (z 309 = true) := by
    simpa [neg7, neg8] using c45
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, neg5] using c2484
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg0, neg5, neg3] using c2539
  have unit252 : (z 252 = true) := by
    simpa [unit253, neg0] using c2433
  have unit257 : (z 257 = true) := by
    simpa [neg7, unit306, neg3] using c39
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg4, unit257] using c142
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit260 : (z 260 = true) := by
    simpa [unit259, neg4] using c191
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg4, unit259, unit306, neg7, neg8, unit309] using c2564
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit206 : (z 206 = true) := by
    simpa [neg3, unit256, neg5] using c36
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit305] using c2441
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, neg9] using c2385
  have unit203 : (z 203 = true) := by
    simpa [unit252, neg6, neg2, unit253, unit303] using c2691
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, neg3] using c88
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit200 : (z 200 = true) := by
    simpa [neg2, unit251, unit252] using c2336
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit251] using c2284
  have unit301 : (z 301 = true) := by
    simpa [neg8, unit303, unit251] using c2343
  have unit154 : (z 154 = true) := by
    simpa [neg6, neg5, unit203] using c2532
  have unit202 : (z 202 = true) := by
    simpa [neg9, unit203] using c2426
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, neg9, unit203] using c2430
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, unit253, unit302, neg3, neg4, unit259] using c2566
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, neg9] using c2331
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg2] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit301] using c2242
  have unit155 : (z 155 = true) := by
    simpa [unit154, neg3, neg6] using c28
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg0, unit202, neg6] using c2480
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit151] using c2467
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, unit259, unit260] using c244
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg6, unit209, unit207, unit206, neg3, neg4] using c2671
  have unit298 : (z 298 = true) := by
    simpa [neg8, neg1, unit248] using c2193
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, neg9] using c2374
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit152, unit153, neg6] using c2523
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit198 : (z 198 = true) := by
    simpa [unit148, unit199, unit200] using c2278
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit103, unit153] using c14
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit249, unit147, unit199] using c2230
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit156] using c123
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit297, unit247, unit195] using c2085
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit158 : (z 158 = true) := by
    simpa [unit106, unit157, unit156] using c179
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit295 : (z 295 = true) := by
    simpa [neg8, unit297, unit245] using c2043
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit159 : (z 159 = true) := by
    simpa [unit107, unit158, unit157] using c229
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit210, unit158] using c282
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit211 : (z 211 = true) := by
    simpa [unit261, unit209, unit159] using c285
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit211, unit159] using c332
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit262, unit160, unit210] using c338
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : (z 294 = true) := by
    simpa [neg7, unit296, unit244] using c1993
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c384
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit262, unit263] using c394
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit309, unit295] using c1947
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit162 : (z 162 = true) := by
    simpa [unit110, unit161, unit160] using c379
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit212] using c433
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c442
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg8, unit242, unit294] using c1896
  have unit189 : (z 189 = true) := by
    simpa [unit139, unit190, unit191] using c1828
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit213, unit111, unit161] using c430
  have unit266 : (z 266 = true) := by
    simpa [neg7, unit264, unit214] using c493
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg7, unit241, unit293] using c1846
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, unit189] using c1774
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, unit213, unit214] using c486
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1718
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, unit214] using c534
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg7, unit238, unit290] using c1696
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1667
  have unit166 : (z 166 = true) := by
    simpa [unit216, unit164, unit114] using c577
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit186] using c1624
  have unit218 : (z 218 = true) := by
    simpa [unit268, unit216, unit166] using c635
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit217, unit165] using c632
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit236, unit288, unit287] using c1595
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg7, unit235, unit287] using c1546
  have unit184 : (z 184 = true) := by
    simpa [unit134, unit185, unit186] using c1578
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit270 : (z 270 = true) := by
    simpa [neg8, unit268, unit218] using c693
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit269, unit217] using c690
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit218, unit166] using c682
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit286] using c1491
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit235, unit185] using c1531
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit236, unit184] using c1535
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c1517
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit309, unit269] using c748
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit285, unit183, unit235] using c1488
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit234, unit184] using c1481
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit133, unit132, unit183] using c1474
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg7, unit220, unit270] using c796
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit233, unit285, unit284] using c1445
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c1434
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c1383
  have unit181 : (z 181 = true) := by
    simpa [unit131, unit182, unit183] using c1428
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit131, unit132] using c1418
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg8, unit221, unit271] using c846
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit180 : (z 180 = true) := by
    simpa [unit130, unit181, unit182] using c1378
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit222, unit120, unit170] using c880
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c1341
  have unit230 : (z 230 = true) := by
    simpa [unit282, unit232, unit180] using c1335
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit231, unit181] using c1331
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit281, unit231] using c1289
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit230, unit180] using c1281
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg8, unit224, unit274] using c996
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit173, unit223, unit224] using c986
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg7, unit229, unit281] using c1246
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit229, unit179] using c1231
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit276, unit174, unit224] using c1038
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  simpa [unit279, unit177, unit227, unit229] using c1188

theorem derive51_2693 (z : ℕ → Bool)
    (c89 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c141 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    : (z 257 = true) ∨ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit256 : (z 256 = true) := by
    simpa [neg0, neg1] using c89
  have unit259 : (z 259 = true) := by
    simpa [neg1, neg0] using c141
  simpa [unit256, unit259] using c2558

theorem derive51_2694 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2692 : (z 254 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    : (z 250 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit309 : (z 309 = true) := by
    simpa [neg5, neg6] using c45
  have unit257 : (z 257 = true) := by
    simpa [neg2] using c2693
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg5, neg1, unit257] using c42
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg2, unit257] using c142
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg2, unit259, unit306, neg5, neg6, unit309] using c2564
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg5, unit303, unit305] using c2443
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, neg7] using c2385
  have unit301 : (z 301 = true) := by
    simpa [neg6, unit303, unit251] using c2343
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, neg4, neg1] using c2538
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit300 : (z 300 = true) := by
    simpa [unit254, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7] using c2692
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg0, unit251, unit252] using c2339
  simpa [neg0, unit302, unit301, unit300] using c2295

theorem derive51_2695 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2564 : ¬ (z 303 = true) ∨ (z 258 = true) ∨ (z 259 = true) ∨ (z 306 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2694 : (z 250 = true) ∨ ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2338 : (z 302 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2381 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 202 = true))
    (c2239 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 250 = true))
    (c2247 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 301 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2189 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 249 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2531 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 154 = true))
    (c2146 : (z 307 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2136 : (z 196 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2088 : (z 297 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c285 : (z 261 = true) ∨ (z 209 = true) ∨ (z 211 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c390 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 211 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1893 : (z 308 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 242 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c448 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 263 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c537 : (z 164 = true) ∨ (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 214 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c591 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1586 : (z 185 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c1539 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 236 = true))
    (c1543 : (z 307 = true) ∨ (z 285 = true) ∨ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1497 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 286 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c1446 : (z 308 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1439 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 234 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1338 : (z 282 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1087 : (z 175 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1143 : (z 308 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 227 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    : ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit257 : (z 257 = true) := by
    simpa [neg1] using c2693
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, unit257] using c142
  have unit260 : (z 260 = true) := by
    simpa [unit259, neg1] using c191
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit309 : (z 309 = true) := by
    simpa [neg4, neg5] using c45
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, neg0, unit257] using c42
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg1, unit259, unit306, neg4, neg5, unit309] using c2564
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, neg3, neg0] using c2538
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit206 : (z 206 = true) := by
    simpa [neg0, unit256, neg2] using c36
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit303, unit305] using c2443
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, neg6] using c2385
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, neg0] using c88
  have unit301 : (z 301 = true) := by
    simpa [neg5, unit303, unit251] using c2343
  have unit250 : (z 250 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c2694
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit301, unit251] using c2289
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, unit250, unit252] using c2338
  have unit300 : (z 300 = true) := by
    simpa [neg4, unit302, unit250] using c2293
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, neg6] using c2326
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, neg6, unit252] using c2381
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit300, unit250] using c2239
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit309, unit301] using c2247
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, neg6] using c2426
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit299, unit249] using c2189
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg5, unit248, unit300] using c2196
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit199, unit198, unit249] using c2232
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit203, neg3, neg2] using c2531
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg4, unit247, unit299] using c2146
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, neg3] using c22
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit246 : (z 246 = true) := by
    simpa [unit196, unit247, unit248] using c2136
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c73
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit207] using c131
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit297, unit195, unit247] using c2088
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit196, unit195, unit246] using c2082
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg1, unit156, unit206] using c138
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c176
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, unit297, unit296] using c2045
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit157] using c225
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit209, unit259, unit260] using c244
  have unit211 : (z 211 = true) := by
    simpa [unit261, unit209, unit159] using c285
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit212 : (z 212 = true) := by
    simpa [unit160, unit211, unit210] using c337
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit242 : (z 242 = true) := by
    simpa [unit294, unit244, unit192] using c1935
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, unit243] using c1932
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [neg4, unit261, unit211] using c343
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit263, unit211] using c390
  have unit264 : (z 264 = true) := by
    simpa [neg5, unit262, unit212] using c393
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit292 : (z 292 = true) := by
    simpa [neg5, unit294, unit242] using c1893
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit309, unit263] using c448
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit264, unit212] using c440
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg4, unit241, unit293] using c1846
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit215 : (z 215 = true) := by
    simpa [unit163, unit214, unit213] using c487
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg4, unit214, unit264] using c496
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit190, unit189, unit240] using c1782
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg5, unit215, unit265] using c546
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit216 : (z 216 = true) := by
    simpa [unit164, unit215, unit214] using c537
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit216] using c581
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit266] using c591
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit267, unit165, unit215] using c588
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit217, unit216] using c634
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, unit219] using c731
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  have unit236 : (z 236 = true) := by
    simpa [unit288, unit238, unit186] using c1635
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit187, unit186, unit237] using c1632
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit220 : (z 220 = true) := by
    simpa [unit270, unit218, unit168] using c735
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit235 : (z 235 = true) := by
    simpa [unit185, unit236, unit237] using c1586
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit272 : (z 272 = true) := by
    simpa [neg4, unit270, unit220] using c793
  have unit221 : (z 221 = true) := by
    simpa [unit169, unit220, unit219] using c787
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c825
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit286, unit236] using c1539
  have unit285 : (z 285 = true) := by
    simpa [neg4, unit287, unit235] using c1543
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg5, unit221, unit271] using c846
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit171, unit222] using c881
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit285, unit235] using c1489
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit309, unit286] using c1497
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit184, unit183, unit234] using c1482
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg5, unit233, unit285] using c1446
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit284, unit234] using c1439
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c1392
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit231 : (z 231 = true) := by
    simpa [unit181, unit232, unit233] using c1386
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit173, unit174, unit225] using c1031
  have unit226 : (z 226 = true) := by
    simpa [unit276, unit224, unit174] using c1035
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit282, unit180, unit232] using c1338
  have unit227 : (z 227 = true) := by
    simpa [unit175, unit226, unit225] using c1087
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c1284
  have unit228 : (z 228 = true) := by
    simpa [unit229, unit230] using c1233
  have unit279 : (z 279 = true) := by
    simpa [neg5, unit277, unit227] using c1143
  simpa [unit229, unit228, unit279, unit227] using c1190

theorem derive51_2696 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c2695 : ¬ (z 205 = true) ∨ (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    : (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit257 : (z 257 = true) := by
    simpa [neg0] using c2693
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit257] using c142
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c2695
  have unit206 : (z 206 = true) := by
    simpa [neg0, unit257, unit256] using c93
  simpa [unit205, neg1, unit206] using c30
