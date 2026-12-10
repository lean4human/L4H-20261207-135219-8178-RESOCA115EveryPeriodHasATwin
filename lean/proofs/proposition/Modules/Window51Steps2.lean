import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_2697 (z : ℕ → Bool)
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c148 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 257 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit256 : (z 256 = true) := by
    simpa [neg0] using c2557
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, neg1, neg2] using c148
  simpa [unit257, unit256, neg1] using c90

theorem derive51_2698 (z : ℕ → Bool)
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2696 : (z 258 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c190 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 207 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c73 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2382 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 200 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2385 : (z 303 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2343 : (z 308 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2289 : (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 251 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2082 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 194 = true))
    (c540 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 214 = true))
    (c546 : (z 308 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c581 : (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 166 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2036 : (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c588 : (z 267 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c731 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 169 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1947 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 295 = true))
    (c1932 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 191 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c787 : (z 169 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c1791 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1782 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 188 = true))
    (c898 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 272 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c987 : (z 173 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1031 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 175 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1641 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1593 : (z 308 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1191 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1296 : (z 308 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit309 : (z 309 = true) := by
    simpa [neg2, neg3] using c45
  have unit258 : (z 258 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c2696
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit309] using c2697
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, unit259] using c147
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit206 : (z 206 = true) := by
    simpa [unit256, unit257, unit258] using c92
  have unit205 : (z 205 = true) := by
    simpa [neg0, unit206] using c30
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit256, neg0, unit206] using c34
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit257, unit205] using c88
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, neg1, unit205] using c2538
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, neg1] using c22
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit154, neg1, neg0] using c2532
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259, unit207] using c190
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg2, unit208, unit258] using c196
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, neg0] using c2484
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c73
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit207] using c131
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, neg1] using c2476
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg3, unit209, unit259] using c246
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c2442
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c176
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit202, neg4, unit252] using c2382
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit251 : (z 251 = true) := by
    simpa [unit303, unit253, neg4] using c2385
  have unit250 : (z 250 = true) := by
    simpa [unit203, unit252, neg1, unit253, unit303] using c2691
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit157] using c225
  have unit210 : (z 210 = true) := by
    simpa [unit158, unit209, unit208] using c237
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, neg4] using c2326
  have unit301 : (z 301 = true) := by
    simpa [neg3, unit303, unit251] using c2343
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit301, unit251] using c2289
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg2, unit250, unit302] using c2296
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c2242
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit300, unit198, unit250] using c2238
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit199, unit198, unit249] using c2232
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c2191
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c441
  have unit214 : (z 214 = true) := by
    simpa [unit264, unit212, unit162] using c435
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit215 : (z 215 = true) := by
    simpa [unit163, unit214, unit213] using c487
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit266 : (z 266 = true) := by
    simpa [neg2, unit264, unit214] using c493
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit245 : (z 245 = true) := by
    simpa [unit297, unit247, unit195] using c2085
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit196, unit195, unit246] using c2082
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit266, unit214] using c540
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, unit215, unit265] using c546
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit164, unit165, unit216] using c581
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit244 : (z 244 = true) := by
    simpa [unit194, unit245, unit246] using c2036
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit267, unit165, unit215] using c588
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : (z 294 = true) := by
    simpa [neg2, unit296, unit244] using c1993
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit217, unit216] using c634
  have unit219 : (z 219 = true) := by
    simpa [unit218, unit217] using c683
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit167, unit168, unit219] using c731
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit309, unit295] using c1947
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit192, unit243] using c1932
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit218, unit268, unit269] using c694
  have unit220 : (z 220 = true) := by
    simpa [unit270, unit218, unit168] using c735
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg3, unit242, unit294] using c1896
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit270, unit269] using c742
  have unit272 : (z 272 = true) := by
    simpa [neg2, unit270, unit220] using c793
  have unit221 : (z 221 = true) := by
    simpa [unit169, unit220, unit219] using c787
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c825
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg2, unit241, unit293] using c1846
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit240 : (z 240 = true) := by
    simpa [unit190, unit241, unit242] using c1836
  have unit273 : (z 273 = true) := by
    simpa [neg3, unit271, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit171, unit222] using c881
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c1791
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit190, unit189, unit240] using c1782
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit309, unit272] using c898
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit172, unit171] using c926
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit239, unit291, unit290] using c1745
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg2, unit223, unit273] using c946
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit225 : (z 225 = true) := by
    simpa [unit173, unit224, unit223] using c987
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c1692
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit173, unit174, unit225] using c1031
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit276, unit174, unit224] using c1038
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c1641
  have unit236 : (z 236 = true) := by
    simpa [unit288, unit238, unit186] using c1635
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit286 : (z 286 = true) := by
    simpa [neg3, unit288, unit236] using c1593
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit287, unit237] using c1589
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  have unit280 : (z 280 = true) := by
    simpa [unit279, unit278] using c1191
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg2, unit235, unit287] using c1546
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit228] using c1181
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit227, unit177] using c1185
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit230 : (z 230 = true) := by
    simpa [unit178, unit229, unit228] using c1237
  have unit281 : (z 281 = true) := by
    simpa [neg2, unit279, unit229] using c1243
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg3, unit230, unit280] using c1296
  simpa [unit282, unit281, unit283] using c1342

theorem derive51_2700 (z : ℕ → Bool)
    (c1832 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 241 = true) ∨ (z 242 = true) ∨ ¬ (z 192 = true) ∨ (z 193 = true) ∨ (z 144 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit191 : (z 191 = true) := by
    simpa [neg0, neg2, neg1] using c1832
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg3, neg0, neg4] using c1880
  have unit141 : (z 141 = true) := by
    simpa [neg5, neg4, unit191] using c1929
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, neg4] using c1923
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1968
  simpa [unit143, unit142, neg6] using c2017

theorem derive51_2701 (z : ℕ → Bool)
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c695 : (z 218 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg1] using c741
  simpa [neg2, neg0, unit269, neg3] using c695

theorem derive51_2702 (z : ℕ → Bool)
    (c2701 : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c748 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 269 = true))
    : (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit270 : (z 270 = true) := by
    simpa [neg0, neg1, neg2] using c2701
  have unit269 : (z 269 = true) := by
    simpa [neg2, unit270] using c692
  simpa [neg0, unit270, neg3, unit269] using c748

theorem derive51_2703 (z : ℕ → Bool)
    (c647 : (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 269 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c190 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 207 = true))
    (c193 : (z 307 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    : (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, neg3, neg2] using c647
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg3, neg2] using c644
  have unit265 : (z 265 = true) := by
    simpa [neg1, neg0] using c541
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg4, unit217, neg3] using c640
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c533
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit265] using c490
  have unit264 : (z 264 = true) := by
    simpa [unit307, neg1, unit214] using c493
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c434
  have unit263 : (z 263 = true) := by
    simpa [unit213, unit264, unit265] using c444
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit262 : (z 262 = true) := by
    simpa [unit212, unit263, unit264] using c394
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit307, unit211, unit263] using c346
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit262] using c340
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c284
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c241
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit209, unit208, unit259] using c190
  have unit258 : (z 258 = true) := by
    simpa [unit307, unit260, unit208] using c193
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c134
  have unit257 : (z 257 = true) := by
    simpa [unit207, unit258, unit259] using c144
  simpa [unit206, unit256, unit257, unit258] using c92

theorem derive51_2704 (z : ℕ → Bool)
    (c2703 : (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c597 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 268 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c746 : (z 309 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    : (z 266 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit267 : (z 267 = true) := by
    simpa [neg0, neg1, neg2, neg4] using c2703
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, unit267, neg2] using c597
  have unit216 : (z 216 = true) := by
    simpa [neg0, unit267, neg2] using c594
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit309, neg1, neg3] using c746
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, neg2, unit216] using c640
  simpa [neg4, unit217, unit219] using c683

theorem derive51_2705 (z : ℕ → Bool)
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c447 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 265 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c297 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 262 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c194 : (z 208 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit267 : (z 267 = true) := by
    simpa [neg1, neg2] using c592
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg3, neg2, neg0] using c640
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1, neg2] using c596
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, neg0, unit267] using c590
  have unit265 : (z 265 = true) := by
    simpa [unit215, neg1, unit267] using c544
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, neg0] using c534
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c483
  have unit264 : (z 264 = true) := by
    simpa [unit214, unit265, neg1] using c494
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit309, unit265] using c447
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit264] using c440
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit262 : (z 262 = true) := by
    simpa [unit212, unit263, unit264] using c394
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c333
  have unit261 : (z 261 = true) := by
    simpa [unit211, unit262, unit263] using c344
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit261] using c290
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit309, unit262] using c297
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit259 : (z 259 = true) := by
    simpa [unit209, unit260, unit261] using c244
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit258 : (z 258 = true) := by
    simpa [unit208, unit259, unit260] using c194
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, unit259] using c147
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit258] using c140
  simpa [unit206, unit256, unit257, unit258] using c92

theorem derive51_2706 (z : ℕ → Bool)
    (c2704 : (z 266 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c497 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 266 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c347 : (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 263 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c190 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 207 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c197 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 260 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true) ∨ ¬ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c2704
  have unit267 : (z 267 = true) := by
    simpa [unit266, neg1] using c592
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, neg1, neg2] using c2705
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg2] using c633
  have unit307 : (z 307 = true) := by
    simpa [unit217, unit267, neg0] using c646
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c584
  have unit265 : (z 265 = true) := by
    simpa [unit215, unit266, unit267] using c544
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c533
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit307, unit266] using c497
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit265] using c490
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c434
  have unit263 : (z 263 = true) := by
    simpa [unit213, unit264, unit265] using c444
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit262 : (z 262 = true) := by
    simpa [unit212, unit263, unit264] using c394
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit262] using c340
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit307, unit263] using c347
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c284
  have unit260 : (z 260 = true) := by
    simpa [unit210, unit261, unit262] using c294
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit259 : (z 259 = true) := by
    simpa [unit209, unit260, unit261] using c244
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit209, unit208, unit259] using c190
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit307, unit260] using c197
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c134
  have unit257 : (z 257 = true) := by
    simpa [unit207, unit258, unit259] using c144
  simpa [unit206, unit256, unit257, unit258] using c92

theorem derive51_2707 (z : ℕ → Bool)
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2706 : ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true) ∨ ¬ (z 271 = true))
    : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit269 : (z 269 = true) := by
    simpa [neg0, neg1] using c692
  simpa [unit269, neg0, neg3, neg2] using c2706

theorem derive51_2708 (z : ℕ → Bool)
    (c2707 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c747 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 271 = true))
    (c744 : (z 219 = true) ∨ (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 271 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c739 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 220 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c590 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 215 = true))
    (c795 : (z 220 = true) ∨ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 270 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c593 : (z 309 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 216 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c845 : (z 221 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c889 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 223 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1043 : (z 309 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 225 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c1039 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 226 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1095 : (z 226 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c194 : (z 208 = true) ∨ (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 260 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1145 : (z 227 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1189 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 229 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2494 : (z 254 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1445 : (z 233 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2444 : (z 253 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c2396 : (z 309 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c1489 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 235 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c2390 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 251 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1639 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 238 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2240 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 248 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c2243 : (z 309 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 249 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2194 : (z 248 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c2096 : (z 309 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1745 : (z 239 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, neg1, neg2] using c2707
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg2, unit268, neg0] using c694
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c641
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit269, neg0, neg1] using c747
  have unit219 : (z 219 = true) := by
    simpa [unit269, neg0, neg1] using c744
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg2, unit219] using c684
  have unit220 : ¬ (z 220 = true) := by
    simpa [neg2, unit219, neg0] using c739
  have unit216 : (z 216 = true) := by
    simpa [unit217, neg2] using c633
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit267] using c590
  have unit272 : (z 272 = true) := by
    simpa [unit220, neg1, neg0] using c795
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit220, unit219] using c784
  have unit266 : (z 266 = true) := by
    simpa [unit309, unit268, unit216] using c593
  have unit265 : (z 265 = true) := by
    simpa [unit215, unit266, unit267] using c544
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c534
  have unit273 : (z 273 = true) := by
    simpa [unit221, unit272, neg1] using c845
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit220] using c833
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c483
  have unit264 : (z 264 = true) := by
    simpa [unit214, unit265, unit266] using c494
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit221, unit222, unit273] using c889
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit309, unit213, unit265] using c446
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit264] using c440
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c392
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c333
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit277 : (z 277 = true) := by
    simpa [unit309, unit275, unit225] using c1043
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c341
  have unit260 : (z 260 = true) := by
    simpa [unit309, unit262, unit210] using c293
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit224, unit225, unit276] using c1039
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit261] using c290
  have unit259 : (z 259 = true) := by
    simpa [unit209, unit260, unit261] using c244
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit278 : (z 278 = true) := by
    simpa [unit226, unit277, unit276] using c1095
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c234
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit258 : (z 258 = true) := by
    simpa [unit208, unit259, unit260] using c194
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : (z 279 = true) := by
    simpa [unit227, unit278, unit277] using c1145
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit309, unit228, unit278] using c1196
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c183
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit227, unit228, unit279] using c1189
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit309, unit207, unit259] using c146
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit258] using c140
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c82
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit206] using c29
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit230, unit231, unit282] using c1339
  have unit283 : (z 283 = true) := by
    simpa [unit309, unit281, unit231] using c1343
  have unit305 : (z 305 = true) := by
    simpa [unit309, unit256, unit255] using c2543
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit205, unit255, unit306] using c2540
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c1384
  have unit284 : (z 284 = true) := by
    simpa [unit232, unit283, unit282] using c1395
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, unit255] using c2484
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit304 : (z 304 = true) := by
    simpa [unit254, unit305, unit306] using c2494
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c1433
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit309, unit234, unit284] using c1496
  have unit285 : (z 285 = true) := by
    simpa [unit233, unit284, unit283] using c1445
  have unit303 : (z 303 = true) := by
    simpa [unit253, unit304, unit305] using c2444
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit309, unit252, unit304] using c2396
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, unit234, unit285] using c1489
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit285] using c1542
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit253, unit252, unit303] using c2390
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c1534
  have unit288 : (z 288 = true) := by
    simpa [unit287, unit286] using c1591
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c1583
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit236, unit237, unit288] using c1639
  have unit249 : (z 249 = true) := by
    simpa [unit250, unit251] using c2283
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit250, unit249, unit300] using c2240
  have unit289 : (z 289 = true) := by
    simpa [unit309, unit287, unit237] using c1643
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit237] using c1684
  have unit299 : (z 299 = true) := by
    simpa [unit309, unit301, unit249] using c2243
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit298 : (z 298 = true) := by
    simpa [unit248, unit299, unit300] using c2194
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit290 : (z 290 = true) := by
    simpa [unit238, unit289, unit288] using c1695
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c1733
  have unit297 : (z 297 = true) := by
    simpa [unit247, unit298, unit299] using c2144
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit309, unit246, unit298] using c2096
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit309, unit240, unit290] using c1796
  have unit291 : (z 291 = true) := by
    simpa [unit239, unit290, unit289] using c1745
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, unit291] using c1842
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit239, unit240, unit291] using c1789
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit309, unit293, unit295] using c1943
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit243] using c1883
  simpa [unit241, unit240, unit242] using c1834

theorem derive51_2709 (z : ℕ → Bool)
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2705 : ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true) ∨ (z 218 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c648 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 267 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg1, neg2] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg1] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit267 : (z 267 = true) := by
    simpa [neg0, unit268] using c592
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg0, unit268, neg2] using c2705
  have unit217 : (z 217 = true) := by
    simpa [unit269, unit268, unit267] using c645
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit269, unit268, unit267] using c648
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c584
  have unit265 : (z 265 = true) := by
    simpa [unit215, neg0, unit267] using c544
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c533
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit265] using c490
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit307, unit214, neg0] using c496
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c434
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, unit265] using c442
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c391
  have unit261 : (z 261 = true) := by
    simpa [unit307, unit263, unit211] using c343
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit262] using c340
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c284
  have unit260 : (z 260 = true) := by
    simpa [unit210, unit261, unit262] using c294
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit259 : (z 259 = true) := by
    simpa [unit209, unit260, unit261] using c244
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit307, unit208, unit260] using c196
  have unit257 : (z 257 = true) := by
    simpa [unit258] using c2693
  simpa [unit258, unit257, unit259] using c142

theorem derive51_2710 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c645 : (z 217 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg1, neg2] using c2709
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg1, neg2] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg1] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : (z 217 = true) := by
    simpa [unit269, unit268, neg0] using c645
  have unit216 : (z 216 = true) := by
    simpa [unit266, neg0, unit268] using c594
  simpa [neg2, unit217, unit268, unit216] using c640

theorem derive51_2711 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c244 : (z 209 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c234 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c282 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 158 = true))
    (c183 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c137 : (z 156 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c226 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2698 : ¬ (z 255 = true) ∨ ¬ (z 204 = true) ∨ (z 307 = true) ∨ (z 308 = true) ∨ ¬ (z 201 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : (z 209 = true) ∨ (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit257 : (z 257 = true) := by
    simpa [neg1] using c2693
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, unit257] using c142
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg1, unit257, unit256] using c96
  have unit206 : (z 206 = true) := by
    simpa [neg1, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [unit259, neg1] using c191
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit259, unit260] using c244
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit264 : (z 264 = true) := by
    simpa [unit263, neg4] using c442
  have unit214 : (z 214 = true) := by
    simpa [neg5, neg4, unit264] using c495
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg5, neg4, unit264] using c498
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit263, unit264] using c394
  have unit215 : (z 215 = true) := by
    simpa [unit214, neg3] using c534
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg5, unit214, neg3] using c538
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit214] using c434
  have unit165 : (z 165 = true) := by
    simpa [neg2, neg3, unit215] using c587
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit263, unit213] using c389
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c526
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c475
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit213] using c432
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c376
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c325
  have unit210 : (z 210 = true) := by
    simpa [unit160, unit211, unit212] using c336
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, unit210] using c234
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit210] using c282
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0] using c183
  have unit156 : (z 156 = true) := by
    simpa [unit208, unit207, unit206] using c137
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c226
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit157, unit156, unit207] using c132
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c74
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit154, unit204, unit255] using c2532
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit255, unit204, unit307, unit308] using c2698
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  simpa [unit202, unit201, unit203] using c2425

theorem derive51_2712 (z : ℕ → Bool)
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c97 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true))
    : (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 308 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg1, neg3] using c298
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg0, neg1] using c342
  have unit307 : (z 307 = true) := by
    simpa [neg2, unit309] using c97
  have unit264 : (z 264 = true) := by
    simpa [unit263, neg0] using c391
  simpa [neg5, neg4, unit307, unit264] using c498

theorem derive51_2713 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c93 : (z 206 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c138 : (z 258 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c175 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 209 = true) ∨ (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit257 : (z 257 = true) := by
    simpa [neg3] using c2693
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg3, unit257] using c142
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg3, unit257, unit256] using c96
  have unit261 : (z 261 = true) := by
    simpa [unit308, unit259, neg2] using c243
  have unit206 : (z 206 = true) := by
    simpa [neg3, unit257, unit256] using c93
  have unit260 : (z 260 = true) := by
    simpa [unit259, neg3] using c191
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, neg1] using c392
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, neg1, unit261] using c348
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg1, unit261] using c345
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, neg6] using c493
  have unit210 : (z 210 = true) := by
    simpa [neg2, unit211] using c284
  have unit208 : (z 208 = true) := by
    simpa [neg2, unit260, unit210] using c239
  have unit212 : (z 212 = true) := by
    simpa [unit211, neg1, unit210] using c340
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit208] using c134
  have unit156 : ¬ (z 156 = true) := by
    simpa [neg3, unit206, unit208] using c138
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit259, unit207, neg2] using c188
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit156] using c175
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, neg2] using c231
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit159] using c325
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, unit161, unit211] using c388
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg5] using c536
  have unit165 : (z 165 = true) := by
    simpa [neg4, neg5, unit215] using c587
  simpa [unit163, unit164, unit215, unit165] using c531

theorem derive51_2714 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c191 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c2711 : (z 209 = true) ∨ (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c243 : (z 308 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 209 = true))
    (c2712 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 308 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2713 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 209 = true) ∨ (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 266 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c489 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 215 = true))
    : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit257 : (z 257 = true) := by
    simpa [neg0] using c2693
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit257] using c142
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit260 : (z 260 = true) := by
    simpa [unit259, neg0] using c191
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg0, unit257, unit256] using c96
  have unit209 : (z 209 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c2711
  have unit261 : (z 261 = true) := by
    simpa [unit308, unit259, unit209] using c243
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit308, unit260, neg3, neg4] using c2712
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit209, neg0, neg1, neg2, neg4] using c2713
  have unit264 : (z 264 = true) := by
    simpa [unit263, neg3] using c442
  have unit214 : (z 214 = true) := by
    simpa [neg4, neg3, unit264] using c495
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit308, unit262, unit264] using c396
  have unit215 : (z 215 = true) := by
    simpa [unit214, neg2] using c534
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit264, unit214] using c439
  simpa [unit213, unit214, neg3, unit215] using c489

theorem derive51_2715 (z : ℕ → Bool)
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c225 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c387 : (z 161 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c585 : (z 267 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    : ¬ (z 262 = true) ∨ (z 307 = true) ∨ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ (z 267 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit210 : (z 210 = true) := by
    simpa [neg6, neg5, neg0] using c294
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg5, neg4] using c290
  have unit212 : (z 212 = true) := by
    simpa [unit211, neg0, unit210] using c340
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg6, neg3, unit210] using c238
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg1, unit211, neg5] using c346
  have unit159 : (z 159 = true) := by
    simpa [unit158, neg2] using c225
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit158, unit159, unit210] using c281
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, neg0] using c392
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, unit264, neg9] using c493
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit213 : (z 213 = true) := by
    simpa [unit161, unit212, unit211] using c387
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit161, unit162, unit213] using c431
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg8, unit215, neg7] using c585
  simpa [unit164, unit163, unit165] using c525

theorem derive51_2716 (z : ℕ → Bool)
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c90 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c94 : (z 308 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c150 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c2715 : ¬ (z 262 = true) ∨ (z 307 = true) ∨ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    : ¬ (z 209 = true) ∨ (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit265 : (z 265 = true) := by
    simpa [neg5, neg4] using c541
  have unit258 : (z 258 = true) := by
    simpa [neg2, neg3, unit265, neg5] using c2714
  have unit256 : (z 256 = true) := by
    simpa [neg1] using c2557
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit258] using c90
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit258, unit257] using c145
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg1, unit258] using c192
  have unit261 : (z 261 = true) := by
    simpa [unit260, neg1] using c241
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg1, unit258] using c2697
  have unit208 : (z 208 = true) := by
    simpa [unit207, neg0] using c184
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg1, unit207, neg0] using c188
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit308 : (z 308 = true) := by
    simpa [unit206, unit256, unit258] using c94
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit309, unit308] using c150
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit307, unit157, unit208, neg0, unit261, unit260, neg2, neg4, neg5] using c2715
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit309, unit260, unit262] using c293
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit264, unit265] using c444
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, neg0] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit158 : (z 158 = true) := by
    simpa [unit210, neg0, unit208] using c237
  have unit214 : (z 214 = true) := by
    simpa [neg5, unit265, unit264] using c495
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit265, unit213] using c490
  have unit161 : (z 161 = true) := by
    simpa [unit211, unit212, unit213] using c386
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit157, unit158, neg0] using c231
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg5, unit214, neg3] using c538
  have unit165 : (z 165 = true) := by
    simpa [neg2, neg3, unit215] using c587
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit160, unit161, unit212] using c381
  have unit163 : (z 163 = true) := by
    simpa [unit162, unit164] using c475
  simpa [unit164, unit163, unit165] using c526

theorem derive51_2717 (z : ℕ → Bool)
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    : (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 309 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg0, neg2] using c342
  have unit210 : ¬ (z 210 = true) := by
    simpa [neg3, neg4, neg0] using c293
  have unit264 : (z 264 = true) := by
    simpa [unit263, neg0] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit264, neg7] using c444
  have unit211 : (z 211 = true) := by
    simpa [unit210, neg1] using c283
  have unit214 : (z 214 = true) := by
    simpa [neg8, neg7, unit264] using c495
  have unit215 : (z 215 = true) := by
    simpa [unit214, neg7, unit213] using c490
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit213] using c384
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c388
  have unit164 : ¬ (z 164 = true) := by
    simpa [neg8, unit214, neg6] using c538
  have unit165 : (z 165 = true) := by
    simpa [neg5, neg6, unit215] using c587
  have unit160 : (z 160 = true) := by
    simpa [unit210, unit211, unit212] using c336
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c526
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  simpa [unit163, unit162, unit164] using c475

theorem derive51_2718 (z : ℕ → Bool)
    (c2717 : (z 262 = true) ∨ (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 309 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    : (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 266 = true) ∨ (z 309 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit262 : (z 262 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg2] using c2717
  have unit210 : (z 210 = true) := by
    simpa [neg4, neg1, unit262] using c294
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, unit210, neg1] using c289
  have unit263 : (z 263 = true) := by
    simpa [unit211, unit262, neg1] using c345
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c334
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  simpa [neg3, unit213, unit263, neg7] using c446

theorem derive51_2719 (z : ℕ → Bool)
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c2697 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2716 : ¬ (z 209 = true) ∨ (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2718 : (z 209 = true) ∨ ¬ (z 261 = true) ∨ (z 266 = true) ∨ (z 309 = true) ∨ (z 260 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true))
    : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit265 : (z 265 = true) := by
    simpa [neg4, neg3] using c541
  have unit258 : (z 258 = true) := by
    simpa [neg1, neg2, unit265, neg4] using c2714
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, unit258] using c192
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, unit258] using c2697
  have unit261 : (z 261 = true) := by
    simpa [unit260, neg0] using c241
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c2716
  simpa [unit209, unit261, neg4, unit309, unit260, neg1, neg2, unit265] using c2718

theorem derive51_2720 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c190 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 207 = true))
    (c134 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c92 : (z 206 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c2558
  have unit207 : ¬ (z 207 = true) := by
    simpa [neg1, neg0, neg2] using c190
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, neg0] using c134
  have unit257 : (z 257 = true) := by
    simpa [unit207, neg3, neg2] using c144
  simpa [unit206, unit256, unit257, neg3] using c92

theorem derive51_2721 (z : ℕ → Bool)
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    : ¬ (z 264 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg2, neg1, neg0] using c439
  simpa [unit214, neg4, neg3, neg0] using c495

theorem derive51_2722 (z : ℕ → Bool)
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2721 : ¬ (z 264 = true) ∨ ¬ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg2, neg1, neg0] using c289
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, neg1] using c334
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit213, unit212, neg3, neg4] using c2721
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, neg3] using c442
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c391
  simpa [unit211, unit263, unit262, neg0] using c345

theorem derive51_2723 (z : ℕ → Bool)
    (c2720 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2722 : ¬ (z 261 = true) ∨ ¬ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg1, neg2] using c2720
  have unit210 : (z 210 = true) := by
    simpa [neg0, unit208] using c233
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit210, neg0, neg3, neg4] using c2722
  have unit260 : (z 260 = true) := by
    simpa [unit208, neg1, neg2] using c195
  simpa [neg0, unit261, unit260, neg1] using c245

theorem derive51_2724 (z : ℕ → Bool)
    (c239 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 210 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, neg2, neg1] using c239
  simpa [neg0, unit260, neg3, neg4] using c195

theorem derive51_2725 (z : ℕ → Bool)
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c343 : (z 307 = true) ∨ (z 261 = true) ∨ (z 263 = true) ∨ ¬ (z 211 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c435 : (z 264 = true) ∨ (z 212 = true) ∨ (z 214 = true) ∨ ¬ (z 162 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    : (z 263 = true) ∨ ¬ (z 262 = true) ∨ (z 158 = true) ∨ (z 261 = true) ∨ (z 307 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg0, neg1] using c392
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg4, neg3, neg0] using c343
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg4, unit264, neg7] using c493
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, neg5] using c334
  have unit159 : (z 159 = true) := by
    simpa [unit211, neg5, neg6] using c287
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit264, unit212, unit214] using c435
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg2, unit159, neg5] using c281
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit162] using c375
  simpa [unit160, unit159, unit161] using c326

theorem derive51_2726 (z : ℕ → Bool)
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2725 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ (z 158 = true) ∨ (z 261 = true) ∨ (z 307 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ (z 266 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    : (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit209 : (z 209 = true) := by
    simpa [neg2, neg3, neg4, neg5] using c2723
  have unit208 : (z 208 = true) := by
    simpa [neg1, unit209, neg2, neg3] using c2724
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, neg2, neg3] using c198
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg2] using c242
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg0, unit208, neg1] using c238
  have unit262 : (z 262 = true) := by
    simpa [unit261, neg0] using c291
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit158, unit261, unit307, neg1, unit209, neg5] using c2725
  have unit264 : (z 264 = true) := by
    simpa [unit263, neg4] using c442
  have unit211 : (z 211 = true) := by
    simpa [unit261, unit262, unit263] using c344
  have unit214 : (z 214 = true) := by
    simpa [neg5, neg4, unit264] using c495
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit262, neg1] using c340
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit214] using c434
  have unit308 : (z 308 = true) := by
    simpa [unit212, unit262, unit264] using c396
  have unit309 : (z 309 = true) := by
    simpa [unit213, unit263, neg4] using c446
  simpa [unit307, unit309, unit308] using c46

theorem derive51_2727 (z : ℕ → Bool)
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2724 : (z 208 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2726 : (z 260 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true))
    : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c2723
  have unit208 : (z 208 = true) := by
    simpa [neg0, unit209, neg1, neg2] using c2724
  have unit260 : (z 260 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c2726
  have unit307 : (z 307 = true) := by
    simpa [unit208, neg2, unit260] using c196
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg4, neg3, unit307] using c498
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, neg3] using c442
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c391
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit262] using c292
  simpa [unit263, unit262, unit307, unit261] using c348

theorem derive51_2728 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c702 : (z 269 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2296 : (z 307 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2180 : (z 248 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1280 : (z 230 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2045 : (z 245 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1326 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1992 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1941 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1444 : (z 233 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c1434 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1535 : (z 286 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1632 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    : ¬ (z 309 = true) ∨ ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 149 = true) ∨ (z 150 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 204 = true) ∨ (z 255 = true) ∨ (z 307 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ (z 269 = true) ∨ ¬ (z 271 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg19] using c2558
  have unit257 : (z 257 = true) := by
    simpa [neg20, neg0, neg19] using c147
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg21, neg16, neg0] using c702
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit205 : (z 205 = true) := by
    simpa [neg17, unit257, neg18] using c87
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit308, neg10, neg22] using c846
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit306, neg14, unit205] using c2538
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, neg11] using c892
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, neg8, neg10] using c888
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg15] using c2483
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit254, neg13, neg14] using c2480
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, neg5, neg9] using c938
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg16, unit253, unit305] using c2446
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit202, neg12] using c2426
  have unit200 : (z 200 = true) := by
    simpa [unit201, unit202] using c2375
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit202, unit254, unit253] using c2437
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, neg4, neg5] using c980
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg7, neg6, unit200] using c2324
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit253] using c2384
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, neg3] using c1026
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, unit224, unit225] using c1036
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg6] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit303, unit302] using c2345
  have unit199 : (z 199 = true) := by
    simpa [unit251, unit201, neg6] using c2327
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg16, unit250, unit302] using c2296
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit249 : (z 249 = true) := by
    simpa [unit301, unit251, unit199] using c2285
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg2, neg1, unit176] using c1123
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit175, neg1] using c1127
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit300, unit198, unit250] using c2238
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit249, unit199] using c2231
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit248, unit146, unit198] using c2180
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, neg1] using c1168
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit227, unit177] using c1185
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit228, unit176] using c1182
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, unit197] using c2126
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit229, unit177] using c1232
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit280, unit178, unit228] using c1238
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, unit247, unit246] using c2087
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c2075
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit230, unit128, unit178] using c1280
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit179] using c1273
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit230, unit229] using c1284
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit230, unit280, unit281] using c1294
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit245, unit297, unit296] using c2045
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, unit143] using c2027
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit144, unit143, unit194] using c2024
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c1326
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c1318
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit230] using c1333
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c1992
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c1375
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit181, unit231, unit232] using c1386
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c1367
  have unit284 : (z 284 = true) := by
    simpa [neg16, unit282, unit232] using c1393
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c1941
  have unit242 : (z 242 = true) := by
    simpa [unit294, unit244, unit192] using c1935
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit233, unit283, unit284] using c1444
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, unit232] using c1434
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit182] using c1423
  have unit183 : (z 183 = true) := by
    simpa [unit233, unit181, unit131] using c1427
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit191] using c1874
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1818
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit285, unit284] using c1492
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c1483
  have unit184 : (z 184 = true) := by
    simpa [unit132, unit183, unit182] using c1479
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg16, unit241, unit293] using c1846
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit285] using c1541
  have unit236 : (z 236 = true) := by
    simpa [unit286, unit234, unit184] using c1535
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit235, unit183] using c1532
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit287, unit235] using c1590
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit237, unit185] using c1632
  simpa [unit186, unit185, unit236, unit184] using c1582

theorem derive51_2729 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c437 : (z 162 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c585 : (z 267 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 165 = true))
    (c432 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 161 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c479 : (z 112 = true) ∨ (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 162 = true))
    (c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c14 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 104 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c2728 : ¬ (z 309 = true) ∨ ¬ (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 149 = true) ∨ (z 150 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 204 = true) ∨ (z 255 = true) ∨ (z 307 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ (z 269 = true) ∨ ¬ (z 271 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c848 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 271 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2481 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 204 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1123 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 126 = true))
    (c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true))
    (c2330 : (z 251 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2293 : (z 307 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 250 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1168 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1179 : (z 126 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c2276 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2287 : (z 199 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1246 : (z 307 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1217 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1273 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 129 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c1282 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1318 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c1379 : (z 130 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c1367 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c1392 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1435 : (z 284 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1493 : (z 309 = true) ∨ (z 284 = true) ∨ (z 286 = true) ∨ ¬ (z 234 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1517 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c1540 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 234 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1880 : (z 242 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, neg4] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, neg4] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg3, neg4] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg3] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, unit268, neg2] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg2, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg2, unit267, unit266] using c2719
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg1] using c240
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg1] using c237
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg1] using c139
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit219 : (z 219 = true) := by
    simpa [neg4, unit217] using c683
  have unit161 : (z 161 = true) := by
    simpa [unit211, unit212, neg0] using c386
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, neg0] using c484
  have unit162 : (z 162 = true) := by
    simpa [unit214, neg0, unit212] using c437
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit267, unit215, unit217] using c585
  have unit163 : (z 163 = true) := by
    simpa [unit162, neg0, unit161] using c432
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit212, unit162] using c381
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit160] using c276
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit210, unit158, unit160] using c280
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit211, unit159, unit161] using c330
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg1, unit158] using c181
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c267
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit158] using c224
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c168
  have unit164 : (z 164 = true) := by
    simpa [unit112, unit163, unit162] using c479
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit112, unit113, unit164] using c523
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c117
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit165, unit164] using c576
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit155] using c72
  have unit167 : (z 167 = true) := by
    simpa [unit166, unit165] using c625
  have unit168 : (z 168 = true) := by
    simpa [neg4, unit166, unit116] using c677
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit103, unit104] using c14
  have unit204 : (z 204 = true) := by
    simpa [unit103, unit154, unit155] using c24
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit167] using c673
  have unit220 : (z 220 = true) := by
    simpa [unit270, neg4, unit168] using c735
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit103] using c2517
  have unit203 : (z 203 = true) := by
    simpa [unit153, unit204, unit154] using c2528
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit272 : (z 272 = true) := by
    simpa [unit307, unit270, unit220] using c793
  have unit221 : (z 221 = true) := by
    simpa [unit220, neg3, unit219] using c790
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit153, unit152, unit203] using c2474
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit170] using c823
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  have unit149 : (z 149 = true) := by
    simpa [unit150, unit151] using c2367
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit173 : (z 173 = true) := by
    simpa [unit121, unit172, unit171] using c929
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit173] using c973
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c1018
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c1067
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit125, unit124, unit173, unit122, unit172, unit149, unit150, unit171, unit222, unit221, unit272, unit203, unit152, unit204, unit255, unit307, unit206, unit207, unit259, unit258, unit269, neg3] using c2728
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit309, unit207, unit259] using c146
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit309] using c45
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit257, unit155, unit207] using c86
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit308, neg3] using c848
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit253 : (z 253 = true) := by
    simpa [unit305, unit255, unit203] using c2485
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit254, unit204] using c2481
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit174, unit173] using c1026
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit253, unit203] using c2431
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, unit202, unit254] using c2438
  have unit200 : (z 200 = true) := by
    simpa [unit150, unit201, unit202] using c2378
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit252, unit253] using c2384
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit150, unit149, unit200] using c2324
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit307, unit226, unit276] using c1096
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit176, unit226] using c1138
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit176] using c1123
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit175, unit125] using c1127
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit251, unit149, unit201] using c2330
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit300 : (z 300 = true) := by
    simpa [unit307, unit302, unit250] using c2293
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c1168
  have unit178 : (z 178 = true) := by
    simpa [unit126, unit177, unit176] using c1179
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit199, unit200] using c2276
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit199] using c2225
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit199, unit251, unit250] using c2287
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit307, unit229, unit279] using c1246
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c1217
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit229, unit177] using c1232
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit179] using c1273
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit281, unit179, unit229] using c1288
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit196 : (z 196 = true) := by
    simpa [unit248, unit198, unit146] using c2177
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit230, unit178] using c1282
  have unit181 : (z 181 = true) := by
    simpa [unit129, unit180, unit179] using c1329
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c1318
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit231] using c1383
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit297 : (z 297 = true) := by
    simpa [unit307, unit299, unit247] using c2143
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit296 : (z 296 = true) := by
    simpa [unit309, unit298, unit246] using c2093
  have unit182 : (z 182 = true) := by
    simpa [unit130, unit181, unit180] using c1379
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c1367
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit283, unit282] using c1392
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit246, unit196] using c2081
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit308, unit297] using c2047
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit233, unit181] using c1432
  have unit234 : (z 234 = true) := by
    simpa [unit284, unit232, unit182] using c1435
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit182] using c1423
  have unit285 : (z 285 = true) := by
    simpa [unit284, unit283] using c1441
  have unit286 : (z 286 = true) := by
    simpa [unit309, unit284, unit234] using c1493
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit144, unit143, unit194] using c2024
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit234, unit182] using c1482
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c1468
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, unit233] using c1490
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit307, unit244, unit296] using c1996
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit235, unit183] using c1532
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c1517
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit286, unit234] using c1540
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit307, unit235, unit285] using c1546
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit287, unit185, unit235] using c1588
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit185] using c1573
  have unit186 : (z 186 = true) := by
    simpa [unit185, unit236, unit184] using c1582
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit242, unit140, unit192] using c1880
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c1634
  have unit187 : (z 187 = true) := by
    simpa [unit135, unit186, unit185] using c1629
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit190, unit191] using c1826
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit190] using c1775
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c1683
  simpa [unit189, unit188, unit239, unit187] using c1732

theorem derive51_2730 (z : ℕ → Bool)
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    : ¬ (z 104 = true) ∨ ¬ (z 159 = true) ∨ (z 103 = true) ∨ ¬ (z 155 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit105 : ¬ (z 105 = true) := by
    simpa [neg2, neg0, neg3] using c71
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit105, neg0] using c118
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit105] using c167
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit106, unit107, neg5] using c223
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, unit107] using c268
  have unit160 : (z 160 = true) := by
    simpa [unit108, neg1, neg5] using c279
  simpa [unit109, neg4, unit160, neg1] using c329

theorem derive51_2731 (z : ℕ → Bool)
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c22 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2730 : ¬ (z 104 = true) ∨ ¬ (z 159 = true) ∨ (z 103 = true) ∨ ¬ (z 155 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c123 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 106 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c168 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c273 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 109 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c629 : (z 115 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c848 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 271 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1897 : (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 294 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1774 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 137 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1728 : (z 137 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1023 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 124 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1678 : (z 136 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1631 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 187 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1177 : (z 228 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 126 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    : ¬ (z 204 = true) ∨ ¬ (z 201 = true) ∨ (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit254 : (z 254 = true) := by
    simpa [neg3, neg2] using c2533
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg7, neg8] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg7, neg8] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg7, neg8] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg7] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg8, unit268, neg6] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg6, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg6, unit267, unit266] using c2719
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit207 : (z 207 = true) := by
    simpa [neg5, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg5] using c139
  have unit155 : (z 155 = true) := by
    simpa [neg2, unit206, unit207] using c84
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg4, unit207, unit259] using c146
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg5] using c240
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg4] using c45
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg5, neg6, neg7, neg8] using c2729
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg6] using c536
  have unit165 : (z 165 = true) := by
    simpa [unit217, neg6, unit215] using c587
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg6, unit164] using c582
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg5] using c237
  have unit219 : (z 219 = true) := by
    simpa [neg8, unit217] using c683
  have unit154 : (z 154 = true) := by
    simpa [neg0, unit155] using c22
  have unit103 : ¬ (z 103 = true) := by
    simpa [neg2, neg0, unit155] using c26
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit159, unit103, unit155, unit161, unit158] using c2730
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit103] using c65
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit104, unit105, unit156] using c123
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg3, unit153, unit154] using c2530
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, neg0] using c2524
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit106, unit105] using c168
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, neg0] using c2476
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, neg3, unit254] using c2487
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit106] using c217
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit159] using c273
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, unit108] using c318
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit200 : (z 200 = true) := by
    simpa [unit252, unit202, unit150] using c2377
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, neg1] using c2374
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, neg1] using c2331
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit214, unit162, unit164] using c480
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit249, unit147, unit199] using c2230
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, unit248, unit247] using c2137
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit297 : (z 297 = true) := by
    simpa [unit307, unit299, unit247] using c2143
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit167 : (z 167 = true) := by
    simpa [unit115, unit166, unit165] using c629
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit307, unit296, unit244] using c1993
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit168 : (z 168 = true) := by
    simpa [unit116, unit167, unit166] using c679
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit193 : (z 193 = true) := by
    simpa [unit143, unit194, unit195] using c2028
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit220 : (z 220 = true) := by
    simpa [unit270, neg8, unit168] using c735
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit272 : (z 272 = true) := by
    simpa [unit307, unit270, unit220] using c793
  have unit221 : (z 221 = true) := by
    simpa [unit220, neg7, unit219] using c790
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit293 : (z 293 = true) := by
    simpa [neg4, unit295, unit243] using c1943
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit308, neg7] using c848
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit308, unit294] using c1897
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit171] using c873
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg4, unit222, unit272] using c896
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg4, unit240, unit292] using c1796
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit307, unit241, unit293] using c1846
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c918
  have unit173 : (z 173 = true) := by
    simpa [unit121, unit172, unit171] using c929
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit307, unit223, unit273] using c946
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit290, unit188, unit240] using c1738
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, unit189] using c1774
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit174 : (z 174 = true) := by
    simpa [unit122, unit173, unit172] using c979
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit187 : (z 187 = true) := by
    simpa [unit137, unit188, unit189] using c1728
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1718
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg4, unit237, unit289] using c1646
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit225, unit123, unit173] using c1030
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit174] using c1023
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit307, unit226, unit276] using c1096
  have unit186 : (z 186 = true) := by
    simpa [unit136, unit187, unit188] using c1678
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit237, unit187] using c1631
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c1117
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit287, unit185, unit237] using c1588
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit178 : (z 178 = true) := by
    simpa [unit228, unit176, unit126] using c1177
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit229, unit177] using c1232
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit281, unit179, unit229] using c1288
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  simpa [unit231, unit281, unit282, unit283] using c1344

theorem derive51_2732 (z : ℕ → Bool)
    (c2426 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit202 : (z 202 = true) := by
    simpa [neg2, neg0] using c2426
  simpa [neg1, neg0, neg3, unit202] using c2482

theorem derive51_2733 (z : ℕ → Bool)
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c221 : (z 56 = true) ∨ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    : ¬ (z 153 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 151 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 163 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) ∨ (z 210 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit154 : (z 154 = true) := by
    simpa [neg6, neg5] using c2525
  have unit103 : (z 103 = true) := by
    simpa [neg6, unit154, neg7] using c24
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg5, neg4, neg0] using c2472
  have unit152 : (z 152 = true) := by
    simpa [neg4, neg0] using c2468
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, neg0] using c20
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg6, unit152, unit103] using c2522
  have unit105 : (z 105 = true) := by
    simpa [unit104, neg7, unit103] using c72
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit106 : (z 106 = true) := by
    simpa [unit105, neg3, unit104] using c124
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, unit103] using c11
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, unit103, unit106] using c2676
  have unit107 : (z 107 = true) := by
    simpa [unit106, neg2, unit105] using c174
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit108 : (z 108 = true) := by
    simpa [unit56, unit107, unit106] using c221
  have unit109 : (z 109 = true) := by
    simpa [unit108, neg1, unit107] using c274
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit53] using c109
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg11, unit108, neg10] using c280
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, unit55] using c210
  have unit162 : (z 162 = true) := by
    simpa [neg9, unit160] using c375
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  have unit111 : (z 111 = true) := by
    simpa [neg9, unit162, neg8] using c428
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit58, unit108] using c322
  simpa [unit110, unit109, unit111] using c368

theorem derive51_2734 (z : ℕ → Bool)
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c45 : (z 307 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2731 : ¬ (z 204 = true) ∨ ¬ (z 201 = true) ∨ (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2732 : ¬ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 254 = true))
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2733 : ¬ (z 153 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 151 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 163 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) ∨ (z 210 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2178 : (z 146 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2131 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 197 = true))
    (c2135 : (z 298 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 196 = true))
    (c2143 : (z 307 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 247 = true))
    (c2093 : (z 309 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 246 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c2089 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 247 = true))
    (c2047 : (z 295 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 297 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1824 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1674 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c893 : (z 309 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 222 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1635 : (z 288 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 186 = true))
    (c1631 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 187 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c998 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 274 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1530 : (z 235 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1040 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1046 : (z 309 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1476 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    : ¬ (z 201 = true) ∨ (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit254 : (z 254 = true) := by
    simpa [neg2, neg1] using c2533
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg6, neg7] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg6, neg7] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg6, neg7] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg6] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg7, unit268, neg5] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg5, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg5, unit267, unit266] using c2719
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit207 : (z 207 = true) := by
    simpa [neg4, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg4] using c139
  have unit155 : (z 155 = true) := by
    simpa [neg1, unit206, unit207] using c84
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, unit207, unit259] using c146
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg2, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg4] using c240
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit308 : (z 308 = true) := by
    simpa [unit307, neg3] using c45
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg4, neg5, neg6, neg7] using c2729
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg5] using c536
  have unit165 : (z 165 = true) := by
    simpa [unit217, neg5, unit215] using c587
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg5, unit164] using c582
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit215, unit165] using c531
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg4] using c237
  have unit219 : (z 219 = true) := by
    simpa [neg7, unit217] using c683
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7] using c2731
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, neg0, unit254] using c2732
  have unit202 : (z 202 = true) := by
    simpa [unit203, unit204] using c2475
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, unit202, neg0] using c2432
  have unit151 : (z 151 = true) := by
    simpa [unit203, unit202, neg0] using c2429
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, unit202, unit254] using c2438
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit302, unit303] using c2342
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit159, unit157, unit156, unit151, unit203, unit204, unit155, unit163, unit161, unit158, unit210] using c2733
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit153, unit103, unit154] using c19
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit104, unit103] using c66
  have unit200 : (z 200 = true) := by
    simpa [unit150, neg0, unit202] using c2378
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c117
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, unit157] using c173
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, neg0] using c2331
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c218
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c267
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit160 : (z 160 = true) := by
    simpa [unit108, unit159, unit158] using c279
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit160] using c323
  have unit197 : (z 197 = true) := by
    simpa [unit147, unit198, unit199] using c2228
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, unit160] using c376
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit196 : (z 196 = true) := by
    simpa [unit146, unit197, unit198] using c2178
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit112 : (z 112 = true) := by
    simpa [unit162, unit163, unit164] using c478
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit247, unit197] using c2131
  have unit246 : (z 246 = true) := by
    simpa [unit298, unit248, unit196] using c2135
  have unit297 : (z 297 = true) := by
    simpa [unit307, unit299, unit247] using c2143
  have unit296 : (z 296 = true) := by
    simpa [neg3, unit298, unit246] using c2093
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, unit163] using c473
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit297, unit247] using c2089
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit308, unit297] using c2047
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit193] using c1974
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1918
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit114, unit115, unit166] using c623
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit307, unit244, unit296] using c1996
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1867
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit217, unit115, unit165] using c630
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg3, unit243, unit295] using c1946
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit190 : (z 190 = true) := by
    simpa [unit140, unit191, unit192] using c1878
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit241, unit139, unit191] using c1830
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, unit190] using c1824
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, unit241, unit240] using c1787
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, neg7, unit219] using c736
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit169] using c773
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg3, unit240, unit292] using c1796
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1768
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, neg6] using c794
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit220, unit219] using c784
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c818
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit186 : (z 186 = true) := by
    simpa [unit238, unit188, unit136] using c1677
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, unit187] using c1674
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg6] using c842
  have unit274 : (z 274 = true) := by
    simpa [neg3, unit272, unit222] using c893
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit223 : (z 223 = true) := by
    simpa [unit273, unit221, unit171] using c885
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg3, unit237, unit289] using c1646
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit236 : (z 236 = true) := by
    simpa [unit288, unit238, unit186] using c1635
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit237, unit187] using c1631
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1618
  have unit275 : (z 275 = true) := by
    simpa [unit307, unit273, unit223] using c943
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit287, unit185, unit237] using c1588
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit236, unit186] using c1581
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c1567
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit308, unit274] using c998
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit235, unit133, unit185] using c1530
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit276, unit224] using c1040
  have unit277 : ¬ (z 277 = true) := by
    simpa [neg3, unit225, unit275] using c1046
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c1476
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit307, unit226, unit276] using c1096
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, unit234, unit233] using c1437
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit176, unit226] using c1138
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c1342
  simpa [unit281, unit280, unit282] using c1291

theorem derive51_2735 (z : ℕ → Bool)
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2467 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit152 : ¬ (z 152 = true) := by
    simpa [neg0, neg1] using c2518
  simpa [unit152, neg2, neg0] using c2467

theorem derive51_2736 (z : ℕ → Bool)
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    : (z 203 = true) ∨ (z 204 = true) ∨ (z 201 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 155 = true) ∨ (z 255 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 161 = true) ∨ (z 214 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit154 : (z 154 = true) := by
    simpa [neg1, neg0] using c2525
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, neg5, neg3] using c2487
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit253, neg2, neg0] using c2427
  have unit156 : (z 156 = true) := by
    simpa [neg4, neg11, unit154] using c80
  have unit103 : (z 103 = true) := by
    simpa [neg1, unit154, neg4] using c24
  have unit157 : (z 157 = true) := by
    simpa [unit156, neg12, neg4] using c132
  have unit159 : (z 159 = true) := by
    simpa [neg10, neg14, unit157] using c232
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, neg4, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, neg10, unit106] using c224
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg13, unit108, neg10] using c280
  have unit162 : (z 162 = true) := by
    simpa [neg8, unit160] using c375
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg9, unit162, neg7] using c480
  have unit111 : (z 111 = true) := by
    simpa [neg8, unit162, neg6] using c428
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit111] using c368
  simpa [unit112, unit111, unit162, unit110] using c424

theorem derive51_2737 (z : ℕ → Bool)
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c325 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg0, neg2] using c276
  simpa [unit160, neg0, neg1] using c325

theorem derive51_2738 (z : ℕ → Bool)
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    : (z 160 = true) ∨ ¬ (z 154 = true) ∨ (z 201 = true) ∨ ¬ (z 155 = true) ∨ (z 255 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 161 = true) ∨ (z 214 = true) ∨ ¬ (z 158 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit159 : (z 159 = true) := by
    simpa [neg8, neg10] using c2737
  have unit162 : (z 162 = true) := by
    simpa [neg8, neg0] using c375
  have unit108 : (z 108 = true) := by
    simpa [neg0, unit159, neg10] using c279
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg9, unit162, neg7] using c480
  have unit111 : (z 111 = true) := by
    simpa [neg8, unit162, neg6] using c428
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit162] using c424
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c368
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit159] using c274
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c218
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c167
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, neg5] using c124
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c66
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit204 : (z 204 = true) := by
    simpa [unit103, neg1, neg3] using c24
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg4, unit153, neg1] using c2530
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  simpa [unit202, neg2, unit203] using c2425

theorem derive51_2739 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2734 : ¬ (z 201 = true) ∨ (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c2738 : (z 160 = true) ∨ ¬ (z 154 = true) ∨ (z 201 = true) ∨ ¬ (z 155 = true) ∨ (z 255 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 161 = true) ∨ (z 214 = true) ∨ ¬ (z 158 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c26 : (z 205 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 155 = true))
    (c2736 : (z 203 = true) ∨ (z 204 = true) ∨ (z 201 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 155 = true) ∨ (z 255 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 161 = true) ∨ (z 214 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true))
    (c2526 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    : (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg5, neg6] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg5, neg6] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg5, neg6] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg5] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg6, unit268, neg4] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg4, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg4, unit267, unit266] using c2719
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg3] using c237
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg3] using c240
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg3, neg4, neg5, neg6] using c2729
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg3, unit158] using c181
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg4] using c536
  have unit165 : (z 165 = true) := by
    simpa [unit217, neg4, unit215] using c587
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit215, unit165] using c531
  have unit207 : (z 207 = true) := by
    simpa [neg3, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg3] using c139
  have unit155 : (z 155 = true) := by
    simpa [neg0, unit206, unit207] using c84
  have unit254 : (z 254 = true) := by
    simpa [neg1, neg0] using c2533
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c2734
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit160 : (z 160 = true) := by
    simpa [unit154, unit201, unit155, neg1, unit156, unit163, unit164, unit161, unit214, unit158] using c2738
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit210, unit158, unit160] using c280
  have unit109 : (z 109 = true) := by
    simpa [unit161, unit160, unit159] using c329
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c268
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c217
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit157] using c174
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg0, unit103, unit155] using c26
  have unit203 : (z 203 = true) := by
    simpa [unit204, unit201, unit254, unit155, neg1, unit163, unit164, unit161, unit214, unit158, unit206, unit207, unit210, unit209] using c2736
  simpa [unit204, unit203, unit154] using c2526

theorem derive51_2740 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c2739 : (z 205 = true) ∨ (z 255 = true) ∨ (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    : (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, neg4] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, neg4] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg3, neg4] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg3] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, unit268, neg2] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg2, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg2, unit267, unit266] using c2719
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg1] using c139
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg1] using c237
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg1] using c240
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c2729
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg1, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, unit207, unit259] using c146
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit257, unit155, unit207] using c86
  simpa [unit205, unit255, neg0, neg1, neg2, neg3, neg4] using c2739

theorem derive51_2741 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2740 : (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c702 : (z 269 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c329 : (z 109 = true) ∨ (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 159 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c217 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c65 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2528 : (z 153 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 154 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c784 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c867 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2328 : (z 149 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c923 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 122 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c2334 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2280 : (z 250 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c968 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c1017 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c943 : (z 307 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true))
    (c940 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 222 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c996 : (z 308 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c990 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 223 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1073 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 125 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1223 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 128 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1227 : (z 229 = true) ∨ (z 177 = true) ∨ (z 179 = true) ∨ ¬ (z 127 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1444 : (z 233 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 160 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg3, neg4] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg3, neg4] using c2710
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg3, neg4] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg3] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, unit268, neg2] using c640
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg2, unit267, unit266] using c2719
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg2, unit265, unit266] using c2714
  have unit309 : (z 309 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c2740
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, unit259] using c147
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg1] using c240
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit259, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg1] using c139
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg1] using c237
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c2729
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg1, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit205] using c2534
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit255] using c2483
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit307, unit253, unit305] using c2446
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit269, unit307, unit309] using c702
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg2] using c536
  have unit165 : (z 165 = true) := by
    simpa [unit217, neg2, unit215] using c587
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg2, unit164] using c582
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit215, unit165] using c531
  have unit219 : (z 219 = true) := by
    simpa [neg4, unit217] using c683
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit210, unit158, neg0] using c280
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, neg0] using c376
  have unit109 : (z 109 = true) := by
    simpa [unit161, neg0, unit159] using c329
  have unit112 : (z 112 = true) := by
    simpa [unit162, unit163, unit164] using c478
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, neg0] using c323
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c268
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c217
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, unit163] using c473
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit157] using c174
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c118
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit114, unit115, unit166] using c623
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c65
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit104, unit103, unit154] using c20
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit217, unit115, unit165] using c630
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit103] using c2518
  have unit203 : (z 203 = true) := by
    simpa [unit153, unit204, unit154] using c2528
  have unit151 : (z 151 = true) := by
    simpa [unit153, unit103] using c2735
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit202 : (z 202 = true) := by
    simpa [unit152, unit203, unit204] using c2478
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, neg4, unit219] using c736
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit169] using c773
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit252 : (z 252 = true) := by
    simpa [unit304, unit254, unit202] using c2435
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit253, unit203] using c2431
  have unit200 : (z 200 = true) := by
    simpa [unit150, unit201, unit202] using c2378
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, neg3] using c794
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit220, unit219] using c784
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c818
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c867
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit303, unit201, unit253] using c2388
  have unit199 : (z 199 = true) := by
    simpa [unit149, unit200, unit201] using c2328
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c2317
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, neg3] using c842
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit172] using c923
  have unit223 : (z 223 = true) := by
    simpa [unit273, unit221, unit171] using c885
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit251, unit252] using c2334
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit303, unit302] using c2345
  have unit249 : (z 249 = true) := by
    simpa [unit301, unit251, unit199] using c2285
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit250, unit148, unit200] using c2280
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c968
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c1017
  have unit275 : (z 275 = true) := by
    simpa [unit307, unit273, unit223] using c943
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit274, unit222] using c940
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit198, unit250, unit249] using c2237
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit199] using c2226
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit308, unit224, unit274] using c996
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit275, unit223] using c990
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit195 : (z 195 = true) := by
    simpa [unit247, unit197, unit145] using c2127
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit276, unit174, unit224] using c1038
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit226, unit124, unit174] using c1080
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit175] using c1073
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit245 : (z 245 = true) := by
    simpa [unit297, unit247, unit195] using c2085
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit177, unit227, unit228] using c1186
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit193] using c1974
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1918
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c1167
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit229, unit228] using c1234
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit178] using c1223
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit307, unit244, unit296] using c1996
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1867
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit179 : (z 179 = true) := by
    simpa [unit229, unit177, unit127] using c1227
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit230, unit280, unit281] using c1294
  have unit180 : (z 180 = true) := by
    simpa [unit128, unit179, unit178] using c1279
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit241, unit139, unit191] using c1830
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit231, unit179] using c1332
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, unit241, unit240] using c1787
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit282] using c1391
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit283, unit181, unit231] using c1388
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit233, unit283, unit284] using c1444
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit285, unit284] using c1492
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit285] using c1541
  simpa [unit288, unit287, unit289] using c1642

theorem derive51_2742 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c237 : (z 158 = true) ∨ (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 208 = true))
    (c198 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 258 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c493 : (z 307 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true))
    (c2729 : ¬ (z 213 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c385 : (z 263 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c587 : (z 165 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c531 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 165 = true))
    (c582 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 164 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2740 : (z 309 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c147 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 259 = true))
    (c702 : (z 269 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2495 : (z 254 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2446 : (z 307 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2741 : ¬ (z 160 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c375 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c2738 : (z 160 = true) ∨ ¬ (z 154 = true) ∨ (z 201 = true) ∨ ¬ (z 155 = true) ∨ (z 255 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 161 = true) ∨ (z 214 = true) ∨ ¬ (z 158 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c2388 : (z 303 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c2345 : (z 251 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2241 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c629 : (z 115 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c735 : (z 270 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 168 = true))
    (c732 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 167 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c793 : (z 307 = true) ∨ (z 270 = true) ∨ (z 272 = true) ∨ ¬ (z 220 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c846 : (z 308 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2437 : (z 202 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2328 : (z 149 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c1023 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 124 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2285 : (z 301 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 199 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2238 : (z 300 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2231 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 199 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c1129 : (z 125 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c2606 : (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c2184 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2195 : (z 248 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c2178 : (z 146 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c1218 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1180 : (z 228 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2142 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c1267 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2085 : (z 297 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 195 = true))
    (c2081 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 196 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c1323 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 130 = true))
    (c1284 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c2039 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 246 = true))
    (c2043 : (z 308 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 245 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1327 : (z 231 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1996 : (z 307 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1382 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 180 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1938 : (z 294 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1440 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1878 : (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1490 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1482 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1546 : (z 307 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1532 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 183 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1785 : (z 291 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1588 : (z 287 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg2, neg3] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg2, neg3] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg2, neg3] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg2] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg3, unit268, neg1] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg1, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg1, unit267, unit266] using c2719
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit219 : (z 219 = true) := by
    simpa [neg3, unit217] using c683
  have unit207 : (z 207 = true) := by
    simpa [neg0, unit259, unit209] using c189
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit210, unit209, neg0] using c240
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg0] using c139
  have unit158 : (z 158 = true) := by
    simpa [unit210, unit209, neg0] using c237
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit260, unit259, unit258] using c198
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit307, unit264, unit266] using c493
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2729
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit263, unit211, unit213] using c385
  have unit164 : (z 164 = true) := by
    simpa [unit214, unit215, neg1] using c536
  have unit165 : (z 165 = true) := by
    simpa [unit217, neg1, unit215] using c587
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit215, unit165] using c531
  have unit166 : (z 166 = true) := by
    simpa [unit165, neg1, unit164] using c582
  have unit159 : (z 159 = true) := by
    simpa [unit161, unit158] using c2737
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg0, unit158] using c181
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit309 : (z 309 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2740
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit309, unit259] using c147
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit269, unit307, unit309] using c702
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit256, unit257] using c38
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit256] using c2541
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit205] using c2534
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit205, unit155] using c27
  have unit253 : (z 253 = true) := by
    simpa [unit254, unit255] using c2483
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit254, unit306, unit305] using c2495
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit307, unit253, unit305] using c2446
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c2391
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2741
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit160] using c375
  have unit108 : (z 108 = true) := by
    simpa [unit160, unit159, unit158] using c279
  have unit201 : (z 201 = true) := by
    simpa [unit160, unit154, unit155, unit255, unit156, unit163, unit164, unit161, unit214, unit158] using c2738
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit214, unit162, unit164] using c480
  have unit111 : (z 111 = true) := by
    simpa [unit161, unit162, unit163] using c428
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit303, unit201, unit253] using c2388
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit162] using c424
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit251, unit303, unit302] using c2345
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c368
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit301, unit302] using c2292
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c2241
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit159] using c274
  have unit167 : (z 167 = true) := by
    simpa [unit115, unit166, unit165] using c629
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c218
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit168 : (z 168 = true) := by
    simpa [unit116, unit167, unit166] using c679
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c167
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit220 : (z 220 = true) := by
    simpa [unit270, neg3, unit168] using c735
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit219, unit167] using c732
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit156] using c124
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit272 : (z 272 = true) := by
    simpa [unit307, unit270, unit220] using c793
  have unit221 : (z 221 = true) := by
    simpa [unit220, neg2, unit219] using c790
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c66
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit308, unit221, neg2] using c846
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit255, unit153, unit154] using c2530
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, unit204] using c2524
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit171] using c873
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c918
  have unit173 : (z 173 = true) := by
    simpa [unit121, unit172, unit171] using c929
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit202, unit254, unit253] using c2437
  have unit200 : (z 200 = true) := by
    simpa [unit252, unit202, unit150] using c2377
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit201] using c2374
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit174 : (z 174 = true) := by
    simpa [unit122, unit173, unit172] using c979
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit250 : (z 250 = true) := by
    simpa [unit251, unit252] using c2333
  have unit199 : (z 199 = true) := by
    simpa [unit149, unit200, unit201] using c2328
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit174] using c1023
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit226 : (z 226 = true) := by
    simpa [unit276, unit224, unit174] using c1035
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit249 : (z 249 = true) := by
    simpa [unit301, unit251, unit199] using c2285
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit277, unit175, unit225] using c1088
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit300, unit198, unit250] using c2238
  have unit197 : (z 197 = true) := by
    simpa [unit198, unit249, unit199] using c2231
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c1117
  have unit177 : (z 177 = true) := by
    simpa [unit125, unit176, unit175] using c1129
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit124, unit177] using c2606
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit248, unit249] using c2184
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit248, unit300, unit299] using c2195
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit196 : (z 196 = true) := by
    simpa [unit146, unit197, unit198] using c2178
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c1218
  have unit229 : (z 229 = true) := by
    simpa [unit279, unit227, unit177] using c1185
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit228, unit126, unit176] using c1180
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit298, unit299] using c2142
  have unit195 : (z 195 = true) := by
    simpa [unit145, unit196, unit197] using c2128
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c1267
  have unit281 : (z 281 = true) := by
    simpa [unit307, unit279, unit229] using c1243
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c1226
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c1275
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit178, unit228, unit229] using c1236
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c2091
  have unit245 : (z 245 = true) := by
    simpa [unit297, unit247, unit195] using c2085
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit246, unit196] using c2081
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit180] using c1323
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit230, unit229] using c1284
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit230, unit280, unit281] using c1294
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit296, unit246] using c2039
  have unit295 : (z 295 = true) := by
    simpa [unit308, unit297, unit245] using c2043
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c1368
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit230] using c1333
  have unit181 : (z 181 = true) := by
    simpa [unit231, unit179, unit129] using c1327
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit307, unit244, unit296] using c1996
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c1417
  have unit284 : (z 284 = true) := by
    simpa [unit307, unit282, unit232] using c1393
  have unit233 : (z 233 = true) := by
    simpa [unit283, unit231, unit181] using c1385
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit232, unit180] using c1382
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit294, unit192, unit244] using c1938
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit284, unit232] using c1440
  have unit285 : (z 285 = true) := by
    simpa [unit308, unit283, unit233] using c1443
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit233, unit181] using c1432
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit190 : (z 190 = true) := by
    simpa [unit140, unit191, unit192] using c1878
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit285, unit233] using c1490
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit234, unit182] using c1482
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit183] using c1473
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit189 : (z 189 = true) := by
    simpa [unit139, unit190, unit191] using c1828
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit307, unit235, unit285] using c1546
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit235, unit183] using c1532
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c1518
  have unit239 : (z 239 = true) := by
    simpa [unit291, unit241, unit189] using c1785
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit287, unit185, unit235] using c1588
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c1567
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  simpa [unit237, unit135, unit185, unit187] using c1630

theorem derive51_2743 (z : ℕ → Bool)
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c2714 : (z 258 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2719 : (z 259 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ (z 267 = true) ∨ (z 266 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2742 : ¬ (z 208 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c95 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 258 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c341 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c393 : (z 308 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 212 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c495 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    : ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg1, neg2] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg1, neg2] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg1, neg2] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg1] using c742
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c691
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg2, unit268, neg0] using c640
  have unit258 : (z 258 = true) := by
    simpa [unit217, neg0, unit265, unit266] using c2714
  have unit259 : (z 259 = true) := by
    simpa [unit217, neg0, unit267, unit266] using c2719
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit259] using c2558
  have unit209 : (z 209 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2723
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit259, unit258, unit265, unit266] using c2727
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg0, neg1, neg2] using c2742
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c184
  have unit260 : (z 260 = true) := by
    simpa [unit208, unit259, unit258] using c195
  have unit257 : (z 257 = true) := by
    simpa [unit207, unit258, unit259] using c144
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit256, unit257, unit258] using c95
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit308, unit209, unit259] using c246
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c292
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c341
  have unit264 : (z 264 = true) := by
    simpa [unit308, unit262, unit212] using c393
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit263] using c389
  have unit214 : (z 214 = true) := by
    simpa [unit266, unit265, unit264] using c495
  simpa [unit213, unit212, unit214] using c434

theorem derive51_2744 (z : ℕ → Bool)
    (c142 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    : ¬ (z 259 = true) ∨ (z 258 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg0] using c142
  simpa [unit257, neg1] using c2693

theorem derive51_2745 (z : ℕ → Bool)
    (c2720 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg0, neg1, neg2] using c2720
  simpa [neg2, unit258] using c2744

theorem derive51_2746 (z : ℕ → Bool)
    (c2708 : ¬ (z 270 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c742 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2709 : ¬ (z 266 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c2710 : ¬ (z 267 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c2743 : ¬ (z 216 = true) ∨ ¬ (z 271 = true) ∨ (z 218 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c643 : (z 307 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 217 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c498 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 264 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c442 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c348 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 261 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c292 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 271 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg0, neg1] using c2708
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, neg0] using c742
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg0, neg1] using c2709
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg0, neg1] using c2710
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c541
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg0, neg1] using c2743
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg1] using c633
  have unit307 : (z 307 = true) := by
    simpa [unit267, unit269, unit217] using c643
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c584
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit266, unit265, unit307] using c498
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c533
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, unit265] using c442
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit265] using c490
  have unit262 : (z 262 = true) := by
    simpa [unit263, unit264] using c391
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c434
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c383
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit263, unit262, unit307] using c348
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit262] using c340
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit261, unit262] using c292
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c284
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c233
  have unit259 : (z 259 = true) := by
    simpa [unit260, unit261] using c241
  simpa [unit208, unit209, unit259] using c2745

theorem derive51_2747 (z : ℕ → Bool)
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c240 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 208 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c389 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 213 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    : (z 210 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit209 : (z 209 = true) := by
    simpa [neg3, neg4] using c2745
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, unit209] using c284
  have unit212 : (z 212 = true) := by
    simpa [unit211, neg0] using c333
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg0, unit209, neg3] using c240
  have unit213 : (z 213 = true) := by
    simpa [unit212, neg1] using c434
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, neg4] using c242
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit212, unit213] using c389
  have unit265 : ¬ (z 265 = true) := by
    simpa [neg2, neg1, unit213] using c490
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  simpa [unit264, unit263, unit265] using c441

theorem derive51_2748 (z : ℕ → Bool)
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2747 : (z 210 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c189 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 209 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c287 : (z 159 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c436 : (z 162 = true) ∨ (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 214 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c641 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c281 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 160 = true))
    (c380 : (z 212 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c248 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 259 = true))
    (c694 : (z 218 = true) ∨ (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 270 = true))
    (c231 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 159 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c353 : (z 262 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c423 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 112 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    (c79 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 156 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c517 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c529 : (z 113 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c573 : (z 113 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 115 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2530 : (z 255 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 154 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c723 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 118 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c2425 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2377 : (z 252 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2374 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 149 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c2383 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2331 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 201 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c843 : (z 308 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 221 = true))
    (c840 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 220 = true))
    (c2346 : (z 308 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2281 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 200 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c873 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 121 = true))
    (c890 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 221 = true))
    (c896 : (z 309 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2291 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2224 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c938 : (z 274 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2234 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2183 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2137 : (z 196 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1023 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 124 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2074 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2084 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2033 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2028 : (z 143 = true) ∨ (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 195 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1117 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c2606 : (z 125 = true) ∨ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 177 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1985 : (z 295 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 193 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c1177 : (z 228 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 126 = true))
    (c1218 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1924 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1939 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 244 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1232 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1279 : (z 128 = true) ∨ (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 178 = true))
    (c1267 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1288 : (z 281 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1842 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1383 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1436 : (z 182 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    : (z 211 = true) ∨ (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit217 : (z 217 = true) := by
    simpa [neg1, neg4] using c633
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg1, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg1] using c533
  have unit210 : (z 210 = true) := by
    simpa [unit214, unit215, neg2, neg3] using c2747
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg4, unit217] using c684
  have unit220 : (z 220 = true) := by
    simpa [unit219, neg4] using c733
  have unit258 : (z 258 = true) := by
    simpa [neg3] using c2744
  have unit209 : (z 209 = true) := by
    simpa [neg2, neg3] using c2745
  have unit207 : (z 207 = true) := by
    simpa [neg2, neg3, unit209] using c189
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, neg2] using c139
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg3] using c2558
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg4] using c2746
  have unit212 : ¬ (z 212 = true) := by
    simpa [neg0, unit210] using c334
  have unit213 : (z 213 = true) := by
    simpa [unit212, neg0] using c383
  have unit159 : (z 159 = true) := by
    simpa [neg0, unit210, unit209] using c287
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, unit210, unit209] using c290
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit213, unit214] using c436
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit212, unit213, unit214] using c439
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit215, unit214, unit213] using c490
  have unit163 : (z 163 = true) := by
    simpa [unit215, unit214, unit213] using c487
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c491
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c441
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, unit265, unit266] using c544
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit214, unit162] using c482
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit213, unit163] using c431
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit212, unit264, unit263] using c395
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg0, unit159, unit161] using c330
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c326
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit262] using c291
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit267] using c641
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, neg1, neg4] using c635
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit210, unit160] using c281
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit212, unit160, unit162] using c380
  have unit307 : (z 307 = true) := by
    simpa [neg2, unit258, unit260] using c196
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit261, unit260, neg3] using c248
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg4, unit268, unit269] using c694
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit209, unit159] using c231
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c317
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit262, unit308, unit307] using c353
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit270] using c791
  have unit156 : (z 156 = true) := by
    simpa [unit157, neg2, unit158] using c181
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit159] using c274
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, unit162] using c423
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit309, unit207, neg3] using c146
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit207, unit157] using c131
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit206, unit156] using c79
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c218
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit112, unit111] using c468
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit257, unit155, unit207] using c86
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, unit154, unit206] using c34
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c167
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit112] using c517
  have unit165 : (z 165 = true) := by
    simpa [unit113, unit164, unit163] using c529
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit156] using c124
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit113, unit114, unit165] using c573
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c66
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit104] using c13
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit204 : (z 204 = true) := by
    simpa [unit103, unit154, unit155] using c24
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit255, unit153, unit154] using c2530
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit103, unit153, unit204] using c2524
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit203, unit204] using c2476
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, unit255, unit254] using c2487
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c2468
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit116, unit117, unit168] using c723
  have unit169 : (z 169 = true) := by
    simpa [unit219, unit167, unit117] using c727
  have unit201 : (z 201 = true) := by
    simpa [unit202, unit203] using c2425
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c2434
  have unit200 : (z 200 = true) := by
    simpa [unit252, unit202, unit150] using c2377
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit151, unit150, unit201] using c2374
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit118, unit117] using c768
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit253] using c2383
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit251, unit201] using c2331
  have unit250 : (z 250 = true) := by
    simpa [unit302, unit252, unit200] using c2335
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit149, unit150] using c2318
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit118] using c817
  have unit171 : (z 171 = true) := by
    simpa [unit119, unit170, unit169] using c829
  have unit273 : (z 273 = true) := by
    simpa [unit308, unit271, unit221] using c843
  have unit222 : (z 222 = true) := by
    simpa [unit221, unit272, unit220] using c840
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit308, unit251, unit303] using c2346
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit250, unit200] using c2281
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit171] using c873
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit273, unit221] using c890
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit309, unit222, unit272] using c896
  have unit300 : (z 300 = true) := by
    simpa [unit301, unit302] using c2291
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit301, unit199, unit251] using c2288
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit148, unit147, unit198] using c2224
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit249, unit147, unit199] using c2230
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c918
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit274, unit172, unit222] using c938
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c2234
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit174 : (z 174 = true) := by
    simpa [unit122, unit173, unit172] using c979
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit247 : (z 247 = true) := by
    simpa [unit248, unit249] using c2183
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit196, unit248, unit247] using c2137
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit225, unit123, unit173] using c1030
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit174] using c1023
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit144, unit195] using c2074
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit246, unit247] using c2084
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit246] using c2033
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c1068
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit193 : (z 193 = true) := by
    simpa [unit143, unit194, unit195] using c2028
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c1117
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit124, unit177] using c2606
  have unit192 : (z 192 = true) := by
    simpa [unit142, unit193, unit194] using c1978
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit243 : (z 243 = true) := by
    simpa [unit295, unit245, unit193] using c1985
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit178 : (z 178 = true) := by
    simpa [unit228, unit176, unit126] using c1177
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c1218
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit192] using c1924
  have unit293 : (z 293 = true) := by
    simpa [unit309, unit295, unit243] using c1943
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit244] using c1939
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit229, unit177] using c1232
  have unit180 : (z 180 = true) := by
    simpa [unit128, unit179, unit178] using c1279
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c1267
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit293, unit243] using c1889
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit308, unit242, unit294] using c1896
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit281, unit179, unit229] using c1288
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit231, unit129, unit179] using c1330
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c1842
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit231] using c1383
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c1376
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit291, unit189, unit241] using c1788
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit182, unit232, unit233] using c1436
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c1484
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c1533
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit238] using c1634
  simpa [unit187, unit239, unit238, unit237] using c1687

theorem derive51_2749 (z : ℕ → Bool)
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c544 : (z 215 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c592 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    : (z 264 = true) ∨ ¬ (z 163 = true) ∨ (z 265 = true) ∨ ¬ (z 212 = true) ∨ (z 216 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit217 : (z 217 = true) := by
    simpa [neg4, neg5] using c633
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg4, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg4] using c533
  have unit266 : (z 266 = true) := by
    simpa [neg2, neg0] using c491
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg0, neg3, unit214] using c438
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit215, neg2, unit266] using c544
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit162, neg1, unit214] using c481
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit267, unit266] using c592
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, neg1] using c526
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, neg4, neg5] using c635
  simpa [unit165, unit164, unit166] using c575

theorem derive51_2750 (z : ℕ → Bool)
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg0, neg2] using c526
  simpa [unit165, neg0, neg1] using c575

theorem derive51_2751 (z : ℕ → Bool)
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c490 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 213 = true))
    (c487 : (z 163 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    (c2749 : (z 264 = true) ∨ ¬ (z 163 = true) ∨ (z 265 = true) ∨ ¬ (z 212 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c481 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 164 = true))
    (c431 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 163 = true))
    (c381 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 162 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c338 : (z 262 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c396 : (z 308 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2562 : ¬ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c502 : (z 265 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    : ¬ (z 213 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit217 : (z 217 = true) := by
    simpa [neg3, neg5] using c633
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg3, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg3] using c533
  have unit212 : (z 212 = true) := by
    simpa [neg1, neg0] using c384
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit215, unit214, neg0] using c490
  have unit163 : (z 163 = true) := by
    simpa [unit215, unit214, neg0] using c487
  have unit264 : (z 264 = true) := by
    simpa [unit163, unit265, unit212, neg3, neg5] using c2749
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg3, unit266, unit267] using c594
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit268, neg3, neg5] using c635
  have unit164 : (z 164 = true) := by
    simpa [unit166, unit163] using c2750
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit214, unit164] using c481
  have unit161 : (z 161 = true) := by
    simpa [unit162, neg0, unit163] using c431
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit212, unit162] using c381
  have unit159 : (z 159 = true) := by
    simpa [unit160, neg1, unit161] using c331
  have unit262 : (z 262 = true) := by
    simpa [unit160, neg2, unit212] using c338
  have unit261 : (z 261 = true) := by
    simpa [unit159, neg4, neg1] using c288
  have unit308 : (z 308 = true) := by
    simpa [unit212, unit262, unit264] using c396
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit264] using c392
  have unit307 : (z 307 = true) := by
    simpa [neg1, unit261, unit263] using c346
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit307, unit308] using c2562
  simpa [unit265, unit309, unit307, unit308] using c502

theorem derive51_2752 (z : ℕ → Bool)
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c2727 : ¬ (z 210 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c545 : (z 215 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c595 : (z 216 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    : ¬ (z 265 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true) ∨ (z 215 = true) ∨ (z 216 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit258 : (z 258 = true) := by
    simpa [neg5] using c2744
  have unit266 : (z 266 = true) := by
    simpa [neg2, neg5, unit258, neg0] using c2727
  have unit267 : (z 267 = true) := by
    simpa [neg3, unit266, neg0] using c545
  simpa [neg4, neg1, unit267, unit266] using c595

theorem derive51_2753 (z : ℕ → Bool)
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2744 : ¬ (z 259 = true) ∨ (z 258 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c246 : (z 308 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c298 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 260 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c502 : (z 265 = true) ∨ (z 309 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    : ¬ (z 261 = true) ∨ (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit209 : (z 209 = true) := by
    simpa [neg3, neg4] using c2745
  have unit258 : (z 258 = true) := by
    simpa [neg4] using c2744
  have unit260 : (z 260 = true) := by
    simpa [neg4, neg0] using c242
  have unit308 : (z 308 = true) := by
    simpa [unit209, neg4, neg0] using c246
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg2, neg0, unit260] using c298
  have unit307 : (z 307 = true) := by
    simpa [neg3, unit258, unit260] using c196
  simpa [neg1, unit309, unit307, unit308] using c502

theorem derive51_2754 (z : ℕ → Bool)
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c485 : (z 265 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true))
    (c2753 : ¬ (z 261 = true) ∨ (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c331 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 161 = true))
    (c376 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    : (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 160 = true) ∨ (z 213 = true) ∨ ¬ (z 211 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit209 : (z 209 = true) := by
    simpa [neg6, neg7] using c2745
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg0, neg3, neg5] using c485
  have unit261 : ¬ (z 261 = true) := by
    simpa [neg0, neg1, neg6, neg7] using c2753
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit261, unit209, neg4] using c288
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, neg2, neg4] using c331
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit161, neg2] using c376
  simpa [unit162, unit161, unit163] using c425

theorem derive51_2755 (z : ℕ → Bool)
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2747 : (z 210 = true) ∨ ¬ (z 214 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2748 : (z 211 = true) ∨ (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true))
    (c2751 : ¬ (z 213 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true) ∨ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c337 : (z 160 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c340 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 210 = true))
    (c2754 : (z 265 = true) ∨ (z 262 = true) ∨ ¬ (z 160 = true) ∨ (z 213 = true) ∨ ¬ (z 211 = true) ∨ (z 215 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true))
    (c2752 : ¬ (z 265 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true) ∨ (z 215 = true) ∨ (z 216 = true) ∨ ¬ (z 259 = true))
    (c2701 : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true))
    (c745 : (z 219 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    : (z 216 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 259 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit209 : (z 209 = true) := by
    simpa [neg1, neg2] using c2745
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3] using c2746
  have unit217 : (z 217 = true) := by
    simpa [neg0, neg3] using c633
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg3, unit217] using c684
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg0, unit217] using c584
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg0] using c533
  have unit210 : (z 210 = true) := by
    simpa [unit214, unit215, neg1, neg2] using c2747
  have unit211 : (z 211 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c2748
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit210, neg0, unit209, neg3] using c2751
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c434
  have unit160 : (z 160 = true) := by
    simpa [unit212, unit211, unit210] using c337
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit212, unit211, unit210] using c340
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit160, unit213, unit211, unit215, neg1, neg2] using c2754
  have unit268 : (z 268 = true) := by
    simpa [unit265, unit210, unit215, neg0, neg2] using c2752
  have unit270 : (z 270 = true) := by
    simpa [unit271, neg3, unit268] using c2701
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit219, unit271, unit270] using c745
  simpa [unit269, unit268, unit270] using c692

theorem derive51_2756 (z : ℕ → Bool)
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c2702 : (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 309 = true))
    (c2701 : (z 270 = true) ∨ (z 271 = true) ∨ (z 218 = true) ∨ ¬ (z 268 = true))
    (c640 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 216 = true))
    (c596 : (z 309 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c443 : (z 309 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 213 = true))
    (c491 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c440 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 212 = true))
    (c384 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c394 : (z 212 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c290 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 209 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 209 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg1, neg2] using c534
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg1] using c483
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg4] using c2746
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit271, neg4, neg0] using c2702
  have unit270 : (z 270 = true) := by
    simpa [unit271, neg4, neg0] using c2701
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, neg0, neg2] using c640
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit309, neg2, neg0] using c596
  have unit269 : (z 269 = true) := by
    simpa [neg0, unit270] using c692
  have unit267 : (z 267 = true) := by
    simpa [unit217, neg0, unit269] using c644
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c542
  have unit263 : (z 263 = true) := by
    simpa [unit309, unit265, unit213] using c443
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c491
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit264] using c440
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c384
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c333
  have unit262 : (z 262 = true) := by
    simpa [unit212, unit263, unit264] using c394
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit211, unit210, neg3] using c290
  simpa [unit211, unit261, unit262, unit263] using c344

theorem derive51_2757 (z : ℕ → Bool)
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c441 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg2, neg1, neg0] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, neg0] using c392
  simpa [unit264, unit263, neg3] using c441

theorem derive51_2758 (z : ℕ → Bool)
    (c425 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c527 : (z 215 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 113 = true))
    (c379 : (z 110 = true) ∨ (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 160 = true))
    (c330 : (z 211 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    : (z 163 = true) ∨ ¬ (z 160 = true) ∨ (z 165 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true) ∨ (z 211 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit161 : (z 161 = true) := by
    simpa [neg3, neg0] using c425
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg6, neg0, neg2] using c527
  have unit110 : (z 110 = true) := by
    simpa [neg3, unit161, neg1] using c379
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg5, neg4, unit161] using c330
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  simpa [unit112, unit111, unit113] using c467

theorem derive51_2759 (z : ℕ → Bool)
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    : ¬ (z 151 = true) ∨ ¬ (z 59 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 109 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit101 : ¬ (z 101 = true) := by
    simpa [neg2, neg0, neg4] using c2472
  have unit152 : (z 152 = true) := by
    simpa [neg0, neg4] using c2468
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg3, unit152, neg5] using c2522
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, neg5] using c11
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, neg5, neg6] using c2676
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit53] using c109
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, unit55] using c210
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  simpa [unit57, unit58, neg7, neg1] using c315

theorem derive51_2760 (z : ℕ → Bool)
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2319 : (z 200 = true) ∨ (z 148 = true) ∨ (z 150 = true) ∨ ¬ (z 98 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2019 : (z 194 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c515 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 63 = true))
    (c519 : (z 164 = true) ∨ (z 112 = true) ∨ (z 114 = true) ∨ ¬ (z 62 = true))
    (c560 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true))
    (c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c621 : (z 64 = true) ∨ (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true))
    (c665 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 66 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c721 : (z 66 = true) ∨ (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c771 : (z 67 = true) ∨ (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 117 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c815 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 69 = true))
    (c827 : (z 221 = true) ∨ (z 169 = true) ∨ (z 171 = true) ∨ ¬ (z 119 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c860 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c909 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true))
    (c1569 : (z 185 = true) ∨ (z 133 = true) ∨ (z 135 = true) ∨ ¬ (z 83 = true))
    (c965 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 72 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1520 : (z 82 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true))
    (c1010 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c1021 : (z 72 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1477 : (z 234 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 132 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1071 : (z 73 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1127 : (z 227 = true) ∨ (z 175 = true) ∨ (z 177 = true) ∨ ¬ (z 125 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1124 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 124 = true))
    (c1180 : (z 228 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    : ¬ (z 152 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 164 = true) ∨ (z 112 = true) ∨ ¬ (z 59 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 110 = true) ∨ (z 273 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit248 : (z 248 = true) := by
    simpa [neg3, neg4] using c2233
  have unit102 : ¬ (z 102 = true) := by
    simpa [neg15, neg0, neg17] using c2522
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg7, neg0] using c2418
  have unit101 : (z 101 = true) := by
    simpa [neg7, neg0, neg16] using c2470
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit149 : (z 149 = true) := by
    simpa [unit150, neg7] using c2367
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, neg0] using c2466
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2410
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2359
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, neg18] using c63
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit148 : (z 148 = true) := by
    simpa [neg6, unit150, unit98] using c2319
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c2209
  have unit147 : (z 147 = true) := by
    simpa [unit148, neg5, unit149] using c2273
  have unit198 : (z 198 = true) := by
    simpa [neg4, neg6, unit148] using c2277
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, neg19] using c215
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg3, unit147, neg5] using c2230
  have unit146 : (z 146 = true) := by
    simpa [unit96, unit147, unit148] using c2220
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit57, unit56] using c260
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, neg3, unit248] using c2187
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit197, unit95, unit147] using c2172
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, neg14, neg20] using c365
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit60, neg14] using c410
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, neg2, neg1] using c2095
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, unit196, unit195] using c2079
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit60] using c459
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg25, unit245, neg1] using c2046
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit142 : (z 142 = true) := by
    simpa [unit194, unit144, unit92] using c2019
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit61, unit62, neg11] using c515
  have unit114 : (z 114 = true) := by
    simpa [neg12, neg13, unit62] using c519
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit63, unit62] using c560
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit141 : (z 141 = true) := by
    simpa [unit91, unit142, unit143] using c1970
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit115 : (z 115 = true) := by
    simpa [unit63, unit114, neg11] using c571
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c609
  have unit116 : (z 116 = true) := by
    simpa [unit64, unit115, unit114] using c621
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit167 : (z 167 = true) := by
    simpa [neg24, neg23, unit115] using c627
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit116] using c665
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit167, unit115] using c674
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg25, unit242, unit294] using c1896
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit169 : ¬ (z 169 = true) := by
    simpa [neg10, unit167] using c726
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c710
  have unit118 : (z 118 = true) := by
    simpa [unit66, unit117, unit116] using c721
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit87, unit86, unit137] using c1716
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit170 : (z 170 = true) := by
    simpa [unit169, neg10] using c775
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c759
  have unit119 : (z 119 = true) := by
    simpa [unit67, unit118, unit117] using c771
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit188, unit86, unit138] using c1722
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit119] using c815
  have unit171 : (z 171 = true) := by
    simpa [neg22, unit169, unit119] using c827
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c860
  have unit223 : (z 223 = true) := by
    simpa [neg21, neg22, unit171] using c885
  have unit172 : (z 172 = true) := by
    simpa [unit171, neg9, unit170] using c882
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit135, unit187, unit186] using c1629
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c909
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg8, unit223] using c984
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg8, unit122, unit172] using c980
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit236, unit134, unit186] using c1580
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit84, unit83, unit134] using c1566
  have unit133 : (z 133 = true) := by
    simpa [unit185, unit135, unit83] using c1569
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit122] using c965
  have unit226 : (z 226 = true) := by
    simpa [unit225, neg8] using c1033
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit225, unit123, unit173] using c1030
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit132 : (z 132 = true) := by
    simpa [unit82, unit133, unit134] using c1520
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c1010
  have unit124 : (z 124 = true) := by
    simpa [unit72, unit123, unit122] using c1021
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c1075
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit175, unit225, unit226] using c1086
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit182 : (z 182 = true) := by
    simpa [unit234, unit184, unit132] using c1477
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit183, unit133] using c1473
  have unit125 : (z 125 = true) := by
    simpa [unit73, unit124, unit123] using c1071
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit175, unit125] using c1127
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit233, unit131, unit183] using c1430
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit176, unit124] using c1124
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit228, unit126, unit176] using c1180
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c1226
  simpa [unit179, unit178, unit180] using c1275

theorem derive51_2761 (z : ℕ → Bool)
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true))
    : ¬ (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ ¬ (z 98 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa [neg1, neg0, neg2] using c2172
  have unit146 : (z 146 = true) := by
    simpa [neg0, neg2] using c2168
  have unit96 : (z 96 = true) := by
    simpa [neg3, neg2, unit146] using c2221
  have unit97 : (z 97 = true) := by
    simpa [unit96, neg4] using c2260
  simpa [unit95, unit96, neg2, unit97] using c2215

theorem derive51_2762 (z : ℕ → Bool)
    (c1783 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit240 : (z 240 = true) := by
    simpa [neg1, neg0] using c1783
  simpa [neg0, unit240, neg2] using c1834

theorem derive51_2763 (z : ℕ → Bool)
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit192 : (z 192 = true) := by
    simpa [neg0, neg1] using c1926
  have unit141 : ¬ (z 141 = true) := by
    simpa [neg3, neg0, neg1] using c1930
  have unit142 : (z 142 = true) := by
    simpa [neg2, neg1, unit192] using c1979
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, neg1] using c1973
  have unit144 : (z 144 = true) := by
    simpa [unit143, neg4] using c2067
  simpa [unit143, unit142, unit144] using c2018

theorem derive51_2764 (z : ℕ → Bool)
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2071 : (z 93 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c2219 : (z 198 = true) ∨ (z 146 = true) ∨ (z 148 = true) ∨ ¬ (z 96 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    : ¬ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true) ∨ (z 194 = true) ∨ (z 145 = true) ∨ (z 198 = true) ∨ (z 148 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg4, neg0] using c2118
  have unit92 : ¬ (z 92 = true) := by
    simpa [neg3, neg2, neg0] using c2022
  have unit93 : (z 93 = true) := by
    simpa [neg4, neg0, neg1] using c2071
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg5, unit146, neg6] using c2219
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit92, unit93, neg0] using c2065
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit94, unit93] using c2110
  simpa [unit95, unit94, unit96] using c2159

theorem derive51_2765 (z : ℕ → Bool)
    (c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c520 : (z 62 = true) ∨ (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 114 = true))
    (c516 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 61 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    : ¬ (z 115 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true) := by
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
  simpa [unit61, neg1, unit62] using c460

theorem derive51_2766 (z : ℕ → Bool)
    (c886 : (z 171 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c937 : (z 172 = true) ∨ (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 222 = true))
    (c881 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 172 = true))
    (c830 : (z 221 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    : ¬ (z 223 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 221 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit171 : (z 171 = true) := by
    simpa [neg6, neg4, neg0] using c886
  have unit172 : (z 172 = true) := by
    simpa [neg3, neg0, neg4] using c937
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg4, unit172] using c881
  have unit119 : ¬ (z 119 = true) := by
    simpa [neg6, neg1, unit171] using c830
  have unit118 : (z 118 = true) := by
    simpa [neg5, neg1, unit170] using c778
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, neg1] using c774
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c718
  simpa [unit116, neg2, unit117] using c667

theorem derive51_2767 (z : ℕ → Bool)
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c928 : (z 121 = true) ∨ (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    : ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 172 = true) ∨ (z 171 = true) ∨ (z 224 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg4, neg2, neg0] using c980
  have unit173 : (z 173 = true) := by
    simpa [neg2, neg0] using c976
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, neg2, neg1] using c924
  simpa [unit121, neg3, neg2, unit173] using c928

theorem derive51_2768 (z : ℕ → Bool)
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1444 : (z 233 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 285 = true))
    : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg0, neg2] using c1342
  have unit284 : (z 284 = true) := by
    simpa [unit283, neg0] using c1391
  simpa [neg1, unit283, unit284, neg3] using c1444

theorem derive51_2769 (z : ℕ → Bool)
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1182 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 176 = true))
    : ¬ (z 230 = true) ∨ ¬ (z 176 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true) ∨ (z 227 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit229 : (z 229 = true) := by
    simpa [neg3, neg0] using c1234
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg2, neg3, neg0] using c1238
  have unit177 : (z 177 = true) := by
    simpa [neg4, neg3, unit229] using c1186
  simpa [unit178, unit177, neg3, neg1] using c1182

theorem derive51_2770 (z : ℕ → Bool)
    (c1538 : (z 286 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg1, neg0, neg2] using c1538
  have unit235 : (z 235 = true) := by
    simpa [neg0, neg2] using c1534
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, neg2, neg4] using c1581
  simpa [unit185, neg3, neg2, unit235] using c1587

theorem derive51_2771 (z : ℕ → Bool)
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c2769 : ¬ (z 230 = true) ∨ ¬ (z 176 = true) ∨ (z 280 = true) ∨ ¬ (z 228 = true) ∨ (z 227 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1075 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    : (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg0, neg6, neg3] using c1036
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, neg3] using c1084
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg5, neg4] using c1144
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg7, unit228, neg4] using c1196
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit231 : (z 231 = true) := by
    simpa [neg2, neg1, unit281] using c1345
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit281, neg1] using c1294
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit281, unit231] using c1289
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit230, unit280, unit228, unit227] using c2769
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit228, unit229] using c1186
  have unit175 : (z 175 = true) := by
    simpa [neg0, unit176] using c1075
  simpa [unit176, unit175, unit177] using c1126

theorem derive51_2772 (z : ℕ → Bool)
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c2767 : ¬ (z 174 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 172 = true) ∨ (z 171 = true) ∨ (z 224 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    : ¬ (z 172 = true) ∨ ¬ (z 174 = true) ∨ (z 171 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg2, neg0] using c876
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg4, neg5, unit170] using c777
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg3, neg0, neg1] using c980
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg1, neg0, neg2, neg3] using c2767
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c917
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c817
  simpa [unit120, unit119, unit121] using c868

theorem derive51_2773 (z : ℕ → Bool)
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2764 : ¬ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true) ∨ (z 194 = true) ∨ (z 145 = true) ∨ (z 198 = true) ∨ (z 148 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c2170 : (z 95 = true) ∨ (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 147 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2771 : (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c2772 : ¬ (z 172 = true) ∨ ¬ (z 174 = true) ∨ (z 171 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    : ¬ (z 192 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 145 = true) ∨ (z 198 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit278 : (z 278 = true) := by
    simpa [neg15, neg16] using c1091
  have unit142 : (z 142 = true) := by
    simpa [neg7, neg6, neg0] using c1979
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg5, neg0] using c1876
  have unit141 : (z 141 = true) := by
    simpa [neg5, neg0, neg6] using c1928
  have unit189 : (z 189 = true) := by
    simpa [unit190, neg5] using c1825
  have unit143 : (z 143 = true) := by
    simpa [unit142, neg6, unit141] using c1974
  have unit140 : (z 140 = true) := by
    simpa [unit141, neg0, unit142] using c1923
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142, neg7, neg11, neg12, neg14] using c2764
  have unit146 : (z 146 = true) := by
    simpa [neg11, unit144] using c2117
  have unit92 : (z 92 = true) := by
    simpa [unit144, unit143, unit142] using c2021
  have unit96 : (z 96 = true) := by
    simpa [neg14, neg13, unit146] using c2221
  have unit95 : (z 95 = true) := by
    simpa [neg11, unit146, neg13] using c2170
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit146, unit96] using c2165
  have unit93 : (z 93 = true) := by
    simpa [unit92, unit94] using c2060
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit142, unit92] using c1965
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit141, unit91] using c1915
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit140, unit90] using c1865
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit190, unit88, unit140] using c1822
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit138, unit190, unit189] using c1779
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, neg4, neg3] using c1737
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, neg3] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, neg2, neg1] using c1645
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg21, unit236, neg1] using c1596
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit286, unit236, unit237, unit186] using c2770
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c1391
  have unit174 : (z 174 = true) := by
    simpa [unit282, unit283, neg9, unit278, neg15, neg17, neg20] using c2771
  have unit226 : (z 226 = true) := by
    simpa [neg16, neg17, unit174] using c1035
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, neg8, neg17, neg18, neg19] using c2772
  have unit173 : (z 173 = true) := by
    simpa [unit172, neg8] using c925
  have unit170 : (z 170 = true) := by
    simpa [neg8, unit172] using c875
  have unit175 : (z 175 = true) := by
    simpa [unit174, neg9, unit173] using c1032
  have unit122 : (z 122 = true) := by
    simpa [unit172, unit173, unit174] using c978
  have unit118 : (z 118 = true) := by
    simpa [neg19, neg10, unit170] using c778
  have unit119 : (z 119 = true) := by
    simpa [neg8, unit170, neg10] using c829
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, unit174] using c1082
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg15, unit175, neg9] using c1088
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg15, unit278] using c1144
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c918
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit174, unit122] using c1024
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit281, unit282] using c1294
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit178 : (z 178 = true) := by
    simpa [unit228, unit229, unit230] using c1236
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  simpa [unit177, unit176, unit178] using c1176

theorem derive51_2774 (z : ℕ → Bool)
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1035 : (z 276 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 174 = true))
    (c2772 : ¬ (z 172 = true) ∨ ¬ (z 174 = true) ∨ (z 171 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    (c1088 : (z 277 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1183 : (z 228 = true) ∨ (z 227 = true) ∨ (z 229 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c1192 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1236 : (z 178 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1176 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    : ¬ (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit278 : (z 278 = true) := by
    simpa [neg5, neg6] using c1091
  have unit226 : (z 226 = true) := by
    simpa [neg6, neg7, neg0] using c1035
  have unit172 : ¬ (z 172 = true) := by
    simpa [neg0, neg2, neg7, neg8, neg9] using c2772
  have unit173 : (z 173 = true) := by
    simpa [unit172, neg2] using c925
  have unit170 : (z 170 = true) := by
    simpa [neg2, unit172] using c875
  have unit175 : (z 175 = true) := by
    simpa [neg0, neg3, unit173] using c1032
  have unit122 : (z 122 = true) := by
    simpa [unit172, unit173, neg0] using c978
  have unit118 : (z 118 = true) := by
    simpa [neg9, neg4, unit170] using c778
  have unit119 : (z 119 = true) := by
    simpa [neg2, unit170, neg4] using c829
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit226, neg0] using c1082
  have unit227 : ¬ (z 227 = true) := by
    simpa [neg5, unit175, neg3] using c1088
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit227, unit226] using c1134
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg5, unit278] using c1144
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit227] using c1183
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c918
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit279, unit278] using c1192
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit124 : (z 124 = true) := by
    simpa [unit123, neg0, unit122] using c1024
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit281, neg1] using c1294
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit178 : (z 178 = true) := by
    simpa [unit228, unit229, unit230] using c1236
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  simpa [unit177, unit176, unit178] using c1176

theorem derive51_2775 (z : ℕ → Bool)
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2774 : ¬ (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2771 : (z 174 = true) ∨ ¬ (z 282 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 309 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1294 : (z 230 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1346 : (z 309 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1234 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1290 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 229 = true))
    : ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit278 : (z 278 = true) := by
    simpa [neg4, neg5] using c1091
  have unit174 : ¬ (z 174 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8] using c2774
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, neg6, neg2] using c1036
  have unit283 : (z 283 = true) := by
    simpa [unit174, neg0, neg2, unit278, neg4, neg6, neg9] using c2771
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, neg2] using c1084
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg4, unit278] using c1144
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg9, unit228, unit278] using c1196
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit281, neg0] using c1294
  have unit231 : ¬ (z 231 = true) := by
    simpa [neg9, unit281, unit283] using c1346
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit230] using c1234
  simpa [unit231, unit230, unit281, unit229] using c1290

theorem derive51_2776 (z : ℕ → Bool)
    (c872 : (z 171 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c860 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c766 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 66 = true))
    (c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c720 : (z 66 = true) ∨ (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true))
    (c670 : (z 65 = true) ∨ (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 117 = true))
    : ¬ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) ∨ (z 122 = true) ∨ (z 171 = true) ∨ (z 115 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg6, neg3, neg0] using c872
  have unit70 : (z 70 = true) := by
    simpa [neg5, neg0, neg1] using c921
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit69, unit70] using c860
  have unit67 : (z 67 = true) := by
    simpa [unit68, unit69] using c809
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit68, unit67, neg4] using c766
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit66, unit67] using c710
  have unit116 : (z 116 = true) := by
    simpa [unit66, neg2, neg4] using c720
  simpa [unit65, neg7, unit116, neg2] using c670

theorem derive51_2777 (z : ℕ → Bool)
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c977 : (z 224 = true) ∨ (z 172 = true) ∨ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c1128 : (z 125 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c2776 : ¬ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true) ∨ (z 122 = true) ∨ (z 171 = true) ∨ (z 115 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1072 : (z 175 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1020 : (z 72 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c1016 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 71 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c866 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 68 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c722 : (z 168 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c716 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 65 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c520 : (z 62 = true) ∨ (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 114 = true))
    (c571 : (z 63 = true) ∨ (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 113 = true))
    (c566 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 62 = true))
    : (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit173 : (z 173 = true) := by
    simpa [neg0, neg4] using c925
  have unit170 : (z 170 = true) := by
    simpa [neg4, neg0] using c875
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg7, neg0, neg3] using c977
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg3, unit173] using c1026
  have unit118 : (z 118 = true) := by
    simpa [neg8, neg5, unit170] using c778
  have unit119 : (z 119 = true) := by
    simpa [neg4, unit170, neg5] using c829
  have unit125 : (z 125 = true) := by
    simpa [unit175, neg1, neg2] using c1128
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg5, unit119] using c773
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit117, unit119, unit118, unit122, neg4, neg6] using c2776
  have unit69 : (z 69 = true) := by
    simpa [unit121, unit120, unit119] using c871
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c967
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit125] using c1068
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit175, unit123, unit125] using c1072
  have unit72 : (z 72 = true) := by
    simpa [unit122, unit123, unit124] using c1020
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit73, unit72, unit123] using c1016
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit71, unit72] using c960
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit70, unit69, unit120] using c866
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit68, unit69] using c810
  have unit66 : (z 66 = true) := by
    simpa [unit67, unit68] using c759
  have unit116 : ¬ (z 116 = true) := by
    simpa [neg8, unit66, unit118] using c722
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit67, unit66, unit117] using c716
  have unit114 : (z 114 = true) := by
    simpa [neg6, unit116] using c617
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c660
  have unit62 : (z 62 = true) := by
    simpa [neg10, neg9, unit114] using c520
  have unit63 : (z 63 = true) := by
    simpa [neg6, unit114, neg9] using c571
  simpa [unit64, unit63, unit114, unit62] using c566

theorem derive51_2778 (z : ℕ → Bool)
    (c979 : (z 122 = true) ∨ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 172 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c967 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c1078 : (z 124 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    : (z 122 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg0, neg6, neg2] using c979
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg0, neg2, neg1] using c924
  have unit175 : (z 175 = true) := by
    simpa [neg6, unit173] using c1025
  have unit123 : (z 123 = true) := by
    simpa [neg0, unit121] using c967
  have unit124 : (z 124 = true) := by
    simpa [neg6, unit175, neg3] using c1078
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg5, unit175, neg4] using c1130
  simpa [unit125, unit124, unit175, unit123] using c1074

theorem derive51_2779 (z : ℕ → Bool)
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c820 : (z 68 = true) ∨ (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 120 = true))
    (c669 : (z 167 = true) ∨ (z 115 = true) ∨ (z 117 = true) ∨ ¬ (z 65 = true))
    (c872 : (z 171 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c816 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 67 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    : ¬ (z 119 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true) ∨ (z 118 = true) ∨ (z 171 = true) ∨ (z 167 = true) ∨ (z 115 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg3, neg0] using c768
  have unit68 : (z 68 = true) := by
    simpa [neg3, neg0, neg2] using c820
  have unit65 : ¬ (z 65 = true) := by
    simpa [neg5, neg6, unit117] using c669
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg4, neg0, neg1] using c872
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit69, unit68, neg0] using c816
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit67, unit68] using c760
  simpa [unit66, unit65, unit67] using c709

theorem derive51_2780 (z : ℕ → Bool)
    (c2778 : (z 122 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c927 : (z 223 = true) ∨ (z 171 = true) ∨ (z 173 = true) ∨ ¬ (z 121 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1026 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1128 : (z 125 = true) ∨ (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true))
    (c2779 : ¬ (z 119 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true) ∨ (z 118 = true) ∨ (z 171 = true) ∨ (z 167 = true) ∨ (z 115 = true))
    (c870 : (z 69 = true) ∨ (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 121 = true))
    (c1068 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1072 : (z 175 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1022 : (z 174 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1009 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c966 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 70 = true))
    (c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    : ¬ (z 120 = true) ∨ (z 118 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit122 : (z 122 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5, neg6] using c2778
  have unit121 : (z 121 = true) := by
    simpa [neg0, unit122] using c918
  have unit173 : (z 173 = true) := by
    simpa [neg8, neg7, unit121] using c927
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg6, unit173] using c1026
  have unit125 : (z 125 = true) := by
    simpa [unit175, neg3, neg4] using c1128
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit121, neg0, neg1, neg7, neg9, neg10] using c2779
  have unit69 : (z 69 = true) := by
    simpa [unit119, neg0, unit121] using c870
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit125] using c1068
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit175, unit123, unit125] using c1072
  have unit72 : ¬ (z 72 = true) := by
    simpa [neg6, unit122, unit124] using c1022
  have unit71 : (z 71 = true) := by
    simpa [unit72, unit73] using c1009
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit72, unit71, unit122] using c966
  simpa [unit70, unit69, unit71] using c910

theorem derive51_2781 (z : ℕ → Bool)
    (c2780 : ¬ (z 120 = true) ∨ (z 118 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true))
    (c817 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c928 : (z 121 = true) ∨ (z 171 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1078 : (z 124 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    : (z 118 = true) ∨ ¬ (z 172 = true) ∨ (z 115 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg2] using c2780
  have unit119 : (z 119 = true) := by
    simpa [neg0, unit120] using c817
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit121, neg7, neg1] using c928
  have unit175 : (z 175 = true) := by
    simpa [neg6, unit173] using c1025
  have unit124 : (z 124 = true) := by
    simpa [neg6, unit175, neg3] using c1078
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg5, unit175, neg4] using c1130
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit124] using c1018
  simpa [unit125, unit124, unit175, unit123] using c1074

theorem derive51_2782 (z : ℕ → Bool)
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1181 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 178 = true))
    (c2777 : (z 172 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true))
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c2781 : (z 118 = true) ∨ ¬ (z 172 = true) ∨ (z 115 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 177 = true) ∨ (z 227 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true))
    : ¬ (z 229 = true) ∨ (z 230 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit225 : (z 225 = true) := by
    simpa [neg7, neg4] using c983
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg2, neg7, unit225] using c1036
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit169 : (z 169 = true) := by
    simpa [neg9, neg5] using c725
  have unit177 : (z 177 = true) := by
    simpa [unit227, unit228, neg0] using c1186
  have unit178 : (z 178 = true) := by
    simpa [neg1, neg0, unit228] using c1237
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit228, unit178] using c1181
  have unit172 : (z 172 = true) := by
    simpa [unit176, unit177, neg2, neg3, unit169, neg6, neg7, neg9, neg10, neg11] using c2777
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg3, unit172] using c876
  have unit118 : ¬ (z 118 = true) := by
    simpa [neg8, neg9, unit170] using c777
  simpa [unit118, unit172, neg6, unit176, unit177, unit227, neg2, neg3, neg4, neg5] using c2781

theorem derive51_2786 (z : ℕ → Bool)
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1594 : (z 236 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1640 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 236 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg1] using c1492
  have unit287 : (z 287 = true) := by
    simpa [unit286, neg0] using c1541
  have unit236 : (z 236 = true) := by
    simpa [unit286, unit287, neg3] using c1594
  have unit237 : (z 237 = true) := by
    simpa [neg4, neg3, unit287] using c1645
  have unit238 : (z 238 = true) := by
    simpa [unit237, neg3, unit236] using c1640
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg4, unit237, neg5] using c1688
  have unit188 : (z 188 = true) := by
    simpa [neg6, neg5, unit238] using c1737
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, neg5] using c1731
  simpa [unit189, unit188, neg2] using c1776

theorem derive51_2787 (z : ℕ → Bool)
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1293 : (z 308 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 230 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2782 : ¬ (z 229 = true) ∨ (z 230 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true))
    (c1185 : (z 279 = true) ∨ (z 227 = true) ∨ (z 229 = true) ∨ ¬ (z 177 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c2786 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true))
    (c2768 : (z 282 = true) ∨ (z 233 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 285 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1336 : (z 180 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1332 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1225 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    : (z 174 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 282 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit225 : (z 225 = true) := by
    simpa [neg13, neg8] using c983
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg0, neg13, unit225] using c1036
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg12, neg11] using c1144
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg18, unit228, neg11] using c1196
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg19, unit280, neg6] using c1293
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg6, unit281] using c1342
  have unit284 : (z 284 = true) := by
    simpa [unit283, neg6] using c1391
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, neg0, neg7, neg8, neg9, neg10, neg13, neg14, neg15, neg16, neg17] using c2782
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit279, unit227, unit229] using c1185
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit229] using c1283
  have unit285 : (z 285 = true) := by
    simpa [unit284, neg1, neg2, neg3, neg4, neg5] using c2786
  have unit233 : (z 233 = true) := by
    simpa [neg6, unit281, unit285] using c2768
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit283, unit231, unit233] using c1388
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit233] using c1384
  have unit180 : (z 180 = true) := by
    simpa [unit230, unit231, unit232] using c1336
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit181, unit180, unit231] using c1332
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c1276
  simpa [unit178, unit177, unit179] using c1225

theorem derive51_2788 (z : ℕ → Bool)
    (c2772 : ¬ (z 172 = true) ∨ ¬ (z 174 = true) ∨ (z 171 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true))
    (c925 : (z 172 = true) ∨ (z 171 = true) ∨ (z 173 = true))
    (c875 : (z 171 = true) ∨ (z 170 = true) ∨ (z 172 = true))
    (c978 : (z 122 = true) ∨ (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c829 : (z 119 = true) ∨ (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 169 = true))
    (c773 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 119 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c922 : (z 172 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c918 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c872 : (z 171 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c816 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 67 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c720 : (z 66 = true) ∨ (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 118 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c666 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 64 = true))
    (c519 : (z 164 = true) ∨ (z 112 = true) ∨ (z 114 = true) ∨ ¬ (z 62 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    : ¬ (z 174 = true) ∨ (z 171 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 164 = true) ∨ (z 112 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit172 : ¬ (z 172 = true) := by
    simpa [neg0, neg1, neg4, neg5, neg6] using c2772
  have unit173 : (z 173 = true) := by
    simpa [unit172, neg1] using c925
  have unit170 : (z 170 = true) := by
    simpa [neg1, unit172] using c875
  have unit122 : (z 122 = true) := by
    simpa [unit172, unit173, neg0] using c978
  have unit118 : (z 118 = true) := by
    simpa [neg6, neg2, unit170] using c778
  have unit119 : (z 119 = true) := by
    simpa [neg1, unit170, neg2] using c829
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg2, unit119] using c773
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit172, unit120, unit122] using c922
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c918
  have unit69 : ¬ (z 69 = true) := by
    simpa [neg1, unit119, unit121] using c872
  have unit68 : (z 68 = true) := by
    simpa [unit69, unit70] using c859
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit69, unit68, unit119] using c816
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit67, unit68] using c760
  have unit116 : (z 116 = true) := by
    simpa [unit66, unit117, unit118] using c720
  have unit65 : (z 65 = true) := by
    simpa [unit66, unit67] using c709
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg3, unit116] using c618
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit66, unit65, unit116] using c666
  have unit62 : ¬ (z 62 = true) := by
    simpa [neg7, neg8, unit114] using c519
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit64, unit65] using c610
  simpa [unit63, unit62, unit64] using c559

theorem derive51_2789 (z : ℕ → Bool)
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c2775 : ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2773 : ¬ (z 192 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 145 = true) ∨ (z 198 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2787 : (z 174 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 282 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    : ¬ (z 242 = true) ∨ (z 293 = true) ∨ (z 243 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ (z 145 = true) ∨ ¬ (z 294 = true) ∨ (z 198 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg3, neg4, neg2, neg10] using c2763
  have unit169 : (z 169 = true) := by
    simpa [neg19, neg8] using c725
  have unit225 : (z 225 = true) := by
    simpa [neg17, neg7] using c983
  have unit282 : ¬ (z 282 = true) := by
    simpa [neg6, unit225, unit169, neg15, neg16, neg17, neg18, neg19, neg22] using c2775
  have unit278 : (z 278 = true) := by
    simpa [neg15, neg16] using c1091
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg23, neg0, neg11] using c1896
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, neg2, neg0] using c1887
  have unit291 : (z 291 = true) := by
    simpa [unit292, neg1] using c1841
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg0] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg0] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg23, unit239, unit291] using c1746
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit288, unit289, unit239, unit240, unit191, neg3, neg4, neg6, unit225, unit169, neg10, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg22, neg23] using c2773
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg5, unit288, unit289, unit239, unit240, unit282, neg6, neg7, neg8, neg9, unit278, neg15, neg17, neg18, neg19, neg20, neg21, neg22, neg23] using c2787
  simpa [unit191, unit190, unit192] using c1875

theorem derive51_2790 (z : ℕ → Bool)
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c366 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 58 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2761 : ¬ (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ ¬ (z 98 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2765 : ¬ (z 115 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2766 : ¬ (z 223 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 221 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c2788 : ¬ (z 174 = true) ∨ (z 171 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 164 = true) ∨ (z 112 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2789 : ¬ (z 242 = true) ∨ (z 293 = true) ∨ (z 243 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ (z 145 = true) ∨ ¬ (z 294 = true) ∨ (z 198 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    : ¬ (z 101 = true) ∨ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 164 = true) ∨ (z 112 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ (z 273 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32⟩
  have unit222 : (z 222 = true) := by
    simpa [neg29, neg14] using c833
  have unit166 : (z 166 = true) := by
    simpa [neg30, neg17] using c575
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg1, neg0] using c2410
  have unit52 : (z 52 = true) := by
    simpa [neg3, neg20, neg0] using c2516
  have unit98 : (z 98 = true) := by
    simpa [unit99, neg1] using c2359
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit99, neg10, neg2] using c2371
  have unit53 : (z 53 = true) := by
    simpa [unit52, neg21, neg3] using c12
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg9, unit98, neg2] using c2322
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg22, unit52] using c64
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit149] using c2267
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, neg9, neg8] using c2279
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg23, unit53] using c116
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg7, unit147, neg8] using c2230
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg24, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg25, unit55] using c216
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, neg7, neg6] using c2187
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit58 : (z 58 = true) := by
    simpa [unit57, neg26, unit56] using c266
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg6] using c2134
  have unit60 : (z 60 = true) := by
    simpa [neg19, neg27, unit58] using c366
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, neg5, neg4] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg32, unit245, neg4] using c2046
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit197, unit147, unit148, unit98] using c2761
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit60, neg16, neg18, neg30] using c2765
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit115, neg30, unit166] using c628
  have unit169 : (z 169 = true) := by
    simpa [neg15, unit167] using c725
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit169, unit115, neg13, unit222, neg15, neg29] using c2766
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg28, neg29, unit223] using c885
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit171, unit169, unit115, neg13, neg14, neg15, neg17, neg18] using c2788
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit293, unit243, unit193, unit194, unit174, unit171, unit223, unit167, unit115, unit145, unit294, unit198, unit147, unit148, neg11, neg12, neg13, neg14, neg15, neg16, neg18, neg31, neg32] using c2789
  simpa [unit243, unit242, unit244] using c1933

theorem derive51_2791 (z : ℕ → Bool)
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c310 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit53 : ¬ (z 53 = true) := by
    simpa [neg0, neg1] using c6
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg0] using c57
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, neg3] using c115
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit55, unit54] using c160
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit55] using c209
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit56, unit57, neg4] using c265
  simpa [unit58, unit57, neg2] using c310

theorem derive51_2792 (z : ℕ → Bool)
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c2365 : (z 98 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 100 = true))
    : ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit149 : (z 149 = true) := by
    simpa [neg0, neg4, neg1] using c2274
  have unit98 : ¬ (z 98 = true) := by
    simpa [neg5, neg0, neg3] using c2322
  have unit99 : (z 99 = true) := by
    simpa [neg6, neg3, unit149] using c2371
  simpa [unit98, unit99, neg3, neg2] using c2365

theorem derive51_2793 (z : ℕ → Bool)
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    : (z 195 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 242 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit194 : ¬ (z 194 = true) := by
    simpa [neg0, neg1] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, neg0] using c2025
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, neg4, neg3] using c2037
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg2, unit193, neg3] using c1988
  simpa [unit243, neg5, unit244] using c1933

theorem derive51_2794 (z : ℕ → Bool)
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2792 : ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2793 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 242 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    : ¬ (z 147 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ (z 200 = true) ∨ (z 201 = true) ∨ (z 151 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit199 : (z 199 = true) := by
    simpa [neg8, neg9] using c2325
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg0, neg6, neg7, unit199, neg8, neg10] using c2792
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, neg0] using c2268
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit148, neg8, unit199] using c2279
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg9, unit149, neg10] using c2369
  have unit196 : (z 196 = true) := by
    simpa [neg4, unit198] using c2175
  have unit97 : (z 97 = true) := by
    simpa [unit99, neg6] using c2629
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg1, neg2, neg3, neg5] using c2793
  have unit145 : (z 145 = true) := by
    simpa [neg4, unit196, unit195] using c2129
  have unit95 : ¬ (z 95 = true) := by
    simpa [neg4, unit145, neg0] using c2172
  have unit146 : (z 146 = true) := by
    simpa [unit145, neg0] using c2168
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit95, neg0, unit97] using c2215
  simpa [unit96, unit148, neg0, unit146] using c2221

theorem derive51_2795 (z : ℕ → Bool)
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2794 : ¬ (z 147 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ (z 200 = true) ∨ (z 201 = true) ∨ (z 151 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2793 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 242 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    : (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 297 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 201 = true) ∨ (z 151 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit248 : (z 248 = true) := by
    simpa [neg5, neg6] using c2233
  have unit199 : (z 199 = true) := by
    simpa [neg7, neg8] using c2325
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg0, neg5, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg10, unit245, neg4] using c2046
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit295, unit245, unit246, neg0, neg1, neg2, neg3, neg7, neg8, neg9] using c2794
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit147, neg0, unit199] using c2228
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg6, unit198, neg7] using c2277
  have unit196 : (z 196 = true) := by
    simpa [neg0, unit198] using c2175
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit295, unit245, unit246, neg1] using c2793
  have unit145 : (z 145 = true) := by
    simpa [neg0, unit196, unit195] using c2129
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit246, unit144, unit196] using c2080
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  simpa [unit243, neg1, unit244] using c1933

theorem derive51_2796 (z : ℕ → Bool)
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit147 : ¬ (z 147 = true) := by
    simpa [neg2, neg0, neg3] using c2230
  have unit198 : (z 198 = true) := by
    simpa [neg0, neg3] using c2226
  have unit148 : (z 148 = true) := by
    simpa [neg4, neg3, unit198] using c2279
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit147, unit148, neg3] using c2273
  simpa [unit149, unit148, neg1] using c2318

theorem derive51_2797 (z : ℕ → Bool)
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2792 : ¬ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true))
    : ¬ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit147 : (z 147 = true) := by
    simpa [neg1, neg0, neg4] using c2228
  have unit148 : (z 148 = true) := by
    simpa [neg5, neg4, neg0] using c2279
  simpa [unit148, unit147, neg2, neg3, neg4, neg5, neg6] using c2792

theorem derive51_2798 (z : ℕ → Bool)
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    : ¬ (z 145 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa [neg4, neg0, neg2] using c2172
  have unit146 : (z 146 = true) := by
    simpa [neg0, neg2] using c2168
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit95, neg2, neg1] using c2215
  simpa [unit96, neg3, neg2, unit146] using c2221

theorem derive51_2799 (z : ℕ → Bool)
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2369 : (z 201 = true) ∨ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2798 : ¬ (z 145 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 197 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c2789 : ¬ (z 242 = true) ∨ (z 293 = true) ∨ (z 243 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ (z 145 = true) ∨ ¬ (z 294 = true) ∨ (z 198 = true) ∨ ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    : ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 197 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 100 = true) ∨ (z 201 = true) ∨ (z 151 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit196 : (z 196 = true) := by
    simpa [neg7, neg2] using c2175
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg1, neg0] using c2268
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg14, unit149, neg15] using c2369
  have unit97 : (z 97 = true) := by
    simpa [unit99, neg13] using c2629
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit97, neg0, neg1, neg7] using c2798
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, neg7, unit196] using c2129
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg4, unit193, neg5] using c1988
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, neg4, neg3] using c1945
  simpa [neg6, unit293, unit243, unit193, unit194, neg8, neg9, neg10, neg11, neg12, unit145, neg3, neg2, neg0, neg1, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24] using c2789

theorem derive51_2800 (z : ℕ → Bool)
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, neg1] using c1726
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, neg5, neg4] using c1737
  have unit186 : (z 186 = true) := by
    simpa [unit187, neg0] using c1675
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, neg4] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, neg3, neg2] using c1645
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg7, unit236, neg2] using c1596
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit286, unit236, unit237, unit186] using c2770
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  simpa [unit234, unit286, unit285, neg6] using c1495

theorem derive51_2801 (z : ℕ → Bool)
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2787 : (z 174 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ (z 282 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2800 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ (z 308 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1872 : (z 191 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 197 = true) ∨ (z 174 = true) ∨ (z 282 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg22, neg6, neg3] using c1896
  have unit225 : (z 225 = true) := by
    simpa [neg16, neg11] using c983
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg8, neg16, unit225] using c1036
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, neg15, neg14] using c1144
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg21, unit228, neg14] using c1196
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg9, unit281] using c1342
  have unit284 : (z 284 = true) := by
    simpa [unit283, neg9] using c1391
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, neg7, neg2] using c2129
  have unit144 : ¬ (z 144 = true) := by
    simpa [neg0, neg1] using c2118
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, neg2] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit143 : (z 143 = true) := by
    simpa [unit144, neg0] using c2067
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg4, unit193, neg5] using c1988
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, neg0] using c2763
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, neg4, neg3] using c1945
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, neg6] using c1887
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg6] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg6] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg22, unit239, unit291] using c1746
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg8, unit288, unit289, unit239, unit240, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22] using c2787
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c1875
  have unit142 : (z 142 = true) := by
    simpa [unit194, unit193, unit192] using c1979
  have unit141 : (z 141 = true) := by
    simpa [unit191, unit192, unit193] using c1928
  have unit92 : (z 92 = true) := by
    simpa [unit144, unit143, unit142] using c2021
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit288, unit289, unit239, unit240, unit284, neg22] using c2800
  have unit138 : (z 138 = true) := by
    simpa [unit190, unit189, unit188] using c1779
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit190, unit138, unit140] using c1822
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit140] using c1818
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit191, unit139, unit141] using c1872
  have unit90 : (z 90 = true) := by
    simpa [unit89, unit88] using c1859
  have unit91 : (z 91 = true) := by
    simpa [unit90, unit92] using c1960
  simpa [unit89, unit90, unit141, unit91] using c1915

theorem derive51_2802 (z : ℕ → Bool)
    (c2475 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c791 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c844 : (z 221 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c892 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c941 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c683 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c371 : (z 59 = true) ∨ (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c478 : (z 112 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c575 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2648 : (z 164 = true) ∨ ¬ (z 168 = true) ∨ (z 165 = true) ∨ (z 218 = true) ∨ (z 214 = true) ∨ (z 162 = true))
    (c736 : (z 168 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c833 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2645 : ¬ (z 224 = true) ∨ (z 220 = true) ∨ (z 274 = true) ∨ (z 221 = true) ∨ (z 270 = true) ∨ (z 218 = true))
    (c994 : (z 224 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c1042 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c1091 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2759 : ¬ (z 151 = true) ∨ ¬ (z 59 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 109 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2337 : (z 200 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c2288 : (z 301 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2196 : (z 308 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2760 : ¬ (z 152 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 164 = true) ∨ (z 112 = true) ∨ ¬ (z 59 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 110 = true) ∨ (z 273 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 308 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c2790 : ¬ (z 101 = true) ∨ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 297 = true) ∨ (z 298 = true) ∨ ¬ (z 248 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 164 = true) ∨ (z 112 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ (z 273 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c366 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 58 = true))
    (c2765 : ¬ (z 115 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 165 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c2766 : ¬ (z 223 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ ¬ (z 222 = true) ∨ (z 168 = true) ∨ (z 221 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c885 : (z 273 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 171 = true))
    (c2775 : ¬ (z 282 = true) ∨ (z 171 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 309 = true))
    (c2788 : ¬ (z 174 = true) ∨ (z 171 = true) ∨ ¬ (z 169 = true) ∨ (z 115 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ (z 164 = true) ∨ (z 112 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1144 : (z 227 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1196 : (z 309 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1342 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2795 : (z 197 = true) ∨ (z 242 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 297 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 201 = true) ∨ (z 151 = true) ∨ (z 308 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2046 : (z 308 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1896 : (z 308 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c2797 : ¬ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2799 : ¬ (z 147 = true) ∨ (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 197 = true) ∨ (z 174 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 100 = true) ∨ (z 201 = true) ∨ (z 151 = true) ∨ (z 277 = true) ∨ (z 276 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true))
    (c2801 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 197 = true) ∨ (z 174 = true) ∨ (z 282 = true) ∨ (z 171 = true) ∨ (z 223 = true) ∨ (z 167 = true) ∨ (z 115 = true) ∨ ¬ (z 278 = true) ∨ (z 277 = true) ∨ (z 224 = true) ∨ (z 220 = true) ∨ (z 168 = true) ∨ ¬ (z 113 = true) ∨ (z 112 = true) ∨ (z 309 = true) ∨ (z 308 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1972 : (z 193 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1746 : (z 308 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2800 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ (z 308 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1871 : (z 89 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    : (z 111 = true) ∨ ¬ (z 300 = true) ∨ (z 301 = true) ∨ ¬ (z 251 = true) ∨ (z 252 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 165 = true) ∨ (z 217 = true) ∨ (z 270 = true) ∨ (z 309 = true) ∨ (z 162 = true) ∨ (z 308 = true) ∨ (z 214 = true) ∨ (z 218 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit202 : (z 202 = true) := by
    simpa [neg5, neg6] using c2475
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg25] using c2746
  have unit272 : (z 272 = true) := by
    simpa [unit271, neg20] using c791
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg17, unit271, unit272] using c844
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, unit272] using c892
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c941
  have unit219 : (z 219 = true) := by
    simpa [neg25, neg19] using c683
  have unit59 : (z 59 = true) := by
    simpa [neg0, neg14, neg15] using c371
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg0, neg14] using c418
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit112, neg22, neg16] using c478
  have unit113 : (z 113 = true) := by
    simpa [unit112, neg0] using c467
  have unit166 : (z 166 = true) := by
    simpa [neg18, unit164] using c575
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit164, neg18, neg25, neg24, neg22] using c2648
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit168, neg25, unit219] using c736
  have unit222 : (z 222 = true) := by
    simpa [neg17, unit220] using c833
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit220, unit274, neg17, neg20, neg25] using c2645
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit224, unit274, unit275] using c994
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c1042
  have unit278 : (z 278 = true) := by
    simpa [unit277, unit276] using c1091
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit59, neg5, neg6, neg7, neg8, neg11, neg15] using c2759
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, neg5, unit202] using c2429
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit200, neg4, neg3] using c2337
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit199, neg3] using c2288
  have unit248 : (z 248 = true) := by
    simpa [unit249, unit250] using c2233
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, neg2, neg1] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg23, unit248, neg1] using c2196
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit297, unit298, unit249, unit250, unit199, unit200, unit151, unit224, unit222, unit168, unit113, unit164, unit112, unit59, neg6, neg7, neg8, neg9, neg12, neg14, unit273, neg17, neg18, neg19, neg23] using c2760
  have unit102 : (z 102 = true) := by
    simpa [unit152, neg7, neg8] using c2520
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit152] using c2417
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit59, neg10, neg13] using c2791
  have unit53 : (z 53 = true) := by
    simpa [unit52, neg8, unit102] using c12
  have unit101 : (z 101 = true) := by
    simpa [unit102, neg7, unit52] using c2515
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg9, unit52] using c64
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit150, unit102, unit297, unit298, unit248, unit249, unit199, unit200, unit151, unit277, unit276, unit224, unit220, unit168, unit113, unit164, unit112, unit59, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, unit273, neg17, neg18, neg21, neg23] using c2790
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg10, unit53] using c116
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg11, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg12, unit55] using c216
  have unit58 : (z 58 = true) := by
    simpa [unit57, neg13, unit56] using c266
  have unit60 : (z 60 = true) := by
    simpa [unit59, neg14, unit58] using c366
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit60, unit113, unit112, neg18] using c2765
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit115, neg18, unit166] using c628
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit169, unit115, unit224, unit222, unit168, neg17] using c2766
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit273, neg17, unit223] using c885
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit171, unit225, unit169, unit277, unit276, unit224, unit220, unit168, neg21] using c2775
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit171, unit169, unit115, unit224, unit220, unit168, unit164, unit112] using c2788
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, unit224, unit225] using c1036
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit227, unit277, unit278] using c1144
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg21, unit228, unit278] using c1196
  have unit281 : (z 281 = true) := by
    simpa [unit280, unit279] using c1241
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit282, unit281] using c1342
  have unit284 : (z 284 = true) := by
    simpa [unit283, unit282] using c1391
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit242 : (z 242 = true) := by
    simpa [unit197, unit100, unit150, unit297, unit249, unit250, unit200, unit201, unit151, neg23] using c2795
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg23, unit245, unit297] using c2046
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg23, unit242, unit294] using c1896
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit100, unit150, unit199, unit200, unit151] using c2797
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit250, unit198, unit200] using c2277
  have unit196 : (z 196 = true) := by
    simpa [unit197, unit198] using c2175
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit198, unit294, unit295, unit245, unit242, unit197, unit174, unit171, unit223, unit167, unit115, unit100, unit201, unit151, unit277, unit276, unit224, unit220, unit168, unit113, unit112, neg21, neg23] using c2799
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit147] using c2267
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit99 : (z 99 = true) := by
    simpa [unit151, unit150, unit149] using c2371
  have unit98 : (z 98 = true) := by
    simpa [unit148, unit149, unit150] using c2320
  have unit97 : (z 97 = true) := by
    simpa [unit98, unit149, unit99] using c2315
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit242, unit197, unit174, unit282, unit171, unit223, unit167, unit115, unit278, unit277, unit224, unit220, unit168, unit113, unit112, neg21, neg23] using c2801
  have unit195 : (z 195 = true) := by
    simpa [unit247, unit197, unit145] using c2127
  have unit95 : (z 95 = true) := by
    simpa [unit147, unit146, unit145] using c2171
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit96 : (z 96 = true) := by
    simpa [unit95, unit97] using c2210
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit146, unit96] using c2165
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit246, unit144, unit196] using c2080
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit145, unit95] using c2115
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit194] using c1975
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit194, unit92, unit144] using c2022
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit193, unit91, unit143] using c1972
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, unit193, unit192] using c1929
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg23, unit239, unit291] using c1746
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit288, unit289, unit239, unit240, unit284, neg23] using c2800
  have unit138 : (z 138 = true) := by
    simpa [unit190, unit189, unit188] using c1779
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit190, unit138, unit140] using c1822
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit140] using c1818
  have unit89 : (z 89 = true) := by
    simpa [unit141, unit140, unit139] using c1871
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit88, unit89, unit140] using c1865
  simpa [unit90, unit89, unit91] using c1910

theorem derive51_2803 (z : ℕ → Bool)
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2800 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ (z 308 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    : ¬ (z 284 = true) ∨ ¬ (z 189 = true) ∨ (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg2, neg5] using c1692
  have unit188 : (z 188 = true) := by
    simpa [neg1, neg5, neg2, neg6, neg4, neg0, neg7] using c2800
  have unit187 : (z 187 = true) := by
    simpa [unit188, neg6, neg1] using c1731
  have unit238 : (z 238 = true) := by
    simpa [unit290, neg4, unit188] using c1735
  have unit138 : (z 138 = true) := by
    simpa [neg3, neg1, unit188] using c1779
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg2, unit187, neg6] using c1688
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, unit188] using c1681
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, neg2, neg5] using c1645
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, neg5] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit234 : (z 234 = true) := by
    simpa [unit286, unit285, neg0] using c1495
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
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit138] using c1718
  simpa [unit135, unit136, unit187, unit137] using c1673

theorem derive51_2804 (z : ℕ → Bool)
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1491 : (z 285 = true) ∨ (z 284 = true) ∨ (z 286 = true))
    (c1547 : (z 285 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 287 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    : (z 284 = true) ∨ ¬ (z 288 = true) ∨ (z 282 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit283 : (z 283 = true) := by
    simpa [neg2, neg0] using c1391
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg0, unit283] using c1442
  have unit286 : (z 286 = true) := by
    simpa [unit285, neg0] using c1491
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit285, unit286, neg3] using c1547
  simpa [unit287, unit286, neg1] using c1592

theorem derive51_2805 (z : ℕ → Bool)
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2803 : ¬ (z 284 = true) ∨ ¬ (z 189 = true) ∨ (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1636 : (z 186 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1589 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 237 = true))
    (c1582 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 184 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1486 : (z 183 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    : (z 289 = true) ∨ (z 190 = true) ∨ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 309 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, neg5] using c1692
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg4, neg0, neg1, neg2, neg5, neg6, neg8] using c2803
  have unit188 : (z 188 = true) := by
    simpa [unit189, neg1] using c1775
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit189, unit188, neg6] using c1732
  have unit238 : (z 238 = true) := by
    simpa [unit290, neg2, unit188] using c1735
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit237 : (z 237 = true) := by
    simpa [unit187, unit238, neg6] using c1686
  have unit236 : (z 236 = true) := by
    simpa [unit186, unit237, unit238] using c1636
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit287 : (z 287 = true) := by
    simpa [neg7, neg0, unit237] using c1643
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg8, unit236, neg5] using c1596
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit287, unit237] using c1589
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit236] using c1582
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit234 : (z 234 = true) := by
    simpa [unit184, unit235, unit236] using c1536
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg8, neg3, unit285] using c1443
  simpa [unit183, unit233, unit234, unit235] using c1486

theorem derive51_2806 (z : ℕ → Bool)
    (c1698 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 288 = true))
    (c1740 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1644 : (z 237 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c1596 : (z 308 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1590 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 235 = true))
    (c1542 : (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 287 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1443 : (z 308 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 233 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    : ¬ (z 289 = true) ∨ (z 240 = true) ∨ (z 283 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit290 : (z 290 = true) := by
    simpa [neg0, neg6, neg3] using c1698
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg1, neg4, unit290] using c1740
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, neg4] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : (z 287 = true) := by
    simpa [unit237, neg3, neg0] using c1644
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg5, unit236, neg3] using c1596
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit237, unit236, unit287] using c1590
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit287] using c1542
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg5, neg2, unit285] using c1443
  simpa [unit234, unit233, unit235] using c1483

theorem derive51_2807 (z : ℕ → Bool)
    (c1692 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c2800 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 288 = true) ∨ (z 289 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ (z 308 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    : (z 238 = true) ∨ ¬ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true) ∨ (z 286 = true) ∨ (z 289 = true) ∨ (z 240 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 239 = true) ∨ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg5, neg8] using c1692
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit290, neg0, neg6] using c1735
  have unit236 : (z 236 = true) := by
    simpa [neg2, neg0] using c1633
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, neg8, neg5, neg9, neg6, neg7, neg10] using c2800
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg3, neg4, unit236, neg2] using c2770
  have unit185 : (z 185 = true) := by
    simpa [neg2, unit236, neg1] using c1587
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  simpa [unit186, unit185, unit187] using c1626
