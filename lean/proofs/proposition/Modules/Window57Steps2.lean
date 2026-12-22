import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3075 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c430 : (z 237 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c424 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 122 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c387 : (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true))
    (c277 : (z 234 = true) ∨ (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 120 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c235 : (z 290 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 176 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c178 : (z 118 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c193 : (z 343 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 232 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1129 : (z 137 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2834 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c2935 : (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 249 = true) ∨ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2737 : (z 226 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1429 : (z 143 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2677 : (z 282 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c2628 : (z 167 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2585 : (z 337 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 223 = true))
    (c1498 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 314 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2428 : (z 163 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1736 : (z 206 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true))
    (c2328 : (z 161 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1777 : (z 264 = true) ∨ (z 206 = true) ∨ (z 208 = true) ∨ ¬ (z 150 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1829 : (z 151 = true) ∨ (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 207 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2128 : (z 157 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    : ¬ (z 239 = true) ∨ (z 128 = true) ∨ ¬ (z 292 = true) ∨ (z 293 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit345 : (z 345 = true) := by
    simpa [neg13, neg15] using c45
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg12, unit345] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg12] using c1041
  have unit308 : (z 308 = true) := by
    simpa [neg12, unit306] using c1091
  have unit183 : (z 183 = true) := by
    simpa [neg9, neg7, neg0] using c587
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg4, neg0] using c484
  have unit236 : (z 236 = true) := by
    simpa [neg4, neg0] using c3018
  have unit182 : (z 182 = true) := by
    simpa [neg4, neg0, neg7] using c536
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg9, unit183, neg6] using c630
  have unit181 : (z 181 = true) := by
    simpa [unit182, neg0, unit183] using c531
  have unit126 : (z 126 = true) := by
    simpa [unit127, neg1] using c617
  have unit129 : (z 129 = true) := by
    simpa [neg1, unit127] using c667
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit127, unit126, unit183] using c574
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg1, unit129, neg8] using c723
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit125, unit126] using c518
  have unit123 : (z 123 = true) := by
    simpa [unit124, unit125] using c467
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit180 : (z 180 = true) := by
    simpa [unit124, unit181, unit182] using c478
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit237, unit123, unit181] using c430
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit124, unit123, unit180] using c424
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c376
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit179, unit237, unit236] using c387
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, neg10] using c873
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, unit123] using c368
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c334
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit235, neg3, neg2] using c345
  have unit191 : (z 191 = true) := by
    simpa [unit133, neg5, neg10] using c929
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c317
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit121, unit120, unit177] using c274
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit178, unit120] using c277
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c283
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, neg2] using c292
  have unit192 : (z 192 = true) := by
    simpa [unit134, unit191, neg5] using c979
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit119, unit120] using c218
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit289 : (z 289 = true) := by
    simpa [neg15, unit291, unit233] using c243
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit234, unit176] using c235
  have unit250 : (z 250 = true) := by
    simpa [unit306, neg14, unit192] using c1035
  have unit193 : (z 193 = true) := by
    simpa [unit192, neg11, unit191] using c1032
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit174 : (z 174 = true) := by
    simpa [unit118, unit175, unit176] using c178
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit288 : (z 288 = true) := by
    simpa [neg13, unit290, unit232] using c193
  have unit251 : ¬ (z 251 = true) := by
    simpa [neg12, unit193, neg11] using c1088
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, neg12, unit308] using c1144
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : (z 195 = true) := by
    simpa [unit137, unit194, unit193] using c1129
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit252, unit138, unit194] using c1180
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit228 : (z 228 = true) := by
    simpa [unit115, unit172, unit173] using c24
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit285, unit171, unit172] using c2830
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit229] using c2834
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit252, unit306, neg11, unit196, unit305] using c2935
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, unit342, unit341] using c2795
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit313, unit345, unit311] using c1348
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg13, unit283, unit341] using c2746
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit226, unit284, unit283] using c2737
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit197, unit141] using c1327
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit339, unit225, unit283] using c2688
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit201 : (z 201 = true) := by
    simpa [unit143, unit200, unit199] using c1429
  have unit224 : (z 224 = true) := by
    simpa [unit282, unit226, unit168] using c2677
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit281, unit339, unit338] using c2645
  have unit315 : (z 315 = true) := by
    simpa [neg15, unit313, unit257] using c1443
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit201] using c1473
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit223 : (z 223 = true) := by
    simpa [unit167, unit224, unit225] using c2628
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg13, unit280, unit338] using c2596
  have unit279 : (z 279 = true) := by
    simpa [unit337, unit281, unit223] using c2585
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit345, unit314] using c1498
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c1518
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg13, unit259, unit315] using c1546
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg15, unit260, unit316] using c1596
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit317, unit203, unit259] using c1588
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit145] using c1567
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit146, unit147, unit204] using c1623
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit336, unit222, unit280] using c2538
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit279, unit223] using c2531
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit317] using c1641
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c1634
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c1683
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147] using c1668
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit261, unit147, unit203] using c1630
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, unit336, unit335] using c2495
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit220 : (z 220 = true) := by
    simpa [unit164, unit221, unit222] using c2478
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit262, unit318, unit319] using c1694
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg15, unit263, unit319] using c1746
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit148] using c1717
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit204] using c1676
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit205] using c1725
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit219 : (z 219 = true) := by
    simpa [unit163, unit220, unit221] using c2428
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit322 : (z 322 = true) := by
    simpa [unit321, unit320] using c1791
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit206, unit262, unit263] using c1736
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit321, unit207, unit263] using c1788
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit149, unit150, unit207] using c1773
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit275 : (z 275 = true) := by
    simpa [unit333, unit277, unit219] using c2385
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit276, unit220] using c2381
  have unit217 : (z 217 = true) := by
    simpa [unit161, unit218, unit219] using c2328
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c1833
  have unit208 : (z 208 = true) := by
    simpa [unit264, unit206, unit150] using c1777
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit265, unit321, unit322] using c1844
  have unit209 : (z 209 = true) := by
    simpa [unit151, unit208, unit207] using c1829
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit331 : (z 331 = true) := by
    simpa [neg15, unit333, unit275] using c2343
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg15, unit266, unit322] using c1896
  have unit267 : (z 267 = true) := by
    simpa [unit323, unit265, unit209] using c1885
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit266, unit208] using c1882
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg13, unit274, unit332] using c2296
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit216] using c2224
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit324, unit210, unit266] using c1938
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c2168
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c1984
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit213 : (z 213 = true) := by
    simpa [unit157, unit214, unit215] using c2128
  simpa [unit327, unit269, unit271, unit213] using c2085

theorem derive57_3076 (z : ℕ → Bool)
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c680 : (z 242 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c3075 : ¬ (z 239 = true) ∨ (z 128 = true) ∨ ¬ (z 292 = true) ∨ (z 293 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c628 : (z 127 = true) ∨ (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 185 = true))
    (c2923 : ¬ (z 186 = true) ∨ ¬ (z 184 = true) ∨ (z 124 = true) ∨ (z 183 = true) ∨ (z 242 = true))
    (c2917 : ¬ (z 186 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 184 = true) ∨ (z 183 = true) ∨ (z 242 = true))
    (c3045 : ¬ (z 184 = true) ∨ (z 180 = true) ∨ (z 238 = true) ∨ (z 183 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c133 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c91 : (z 344 = true) ∨ (z 286 = true) ∨ (z 288 = true) ∨ ¬ (z 230 = true))
    : ¬ (z 184 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 185 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true) ∨ (z 297 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit292 : (z 292 = true) := by
    simpa [neg1, neg2] using c391
  have unit240 : (z 240 = true) := by
    simpa [neg9, neg6] using c633
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg6, neg0, neg7] using c680
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit128, unit292, neg1, neg3, neg4, neg5, unit240, neg7, neg9, neg10, neg11, neg12, neg13, neg14, neg15] using c3075
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg8, unit239, neg9] using c585
  have unit237 : (z 237 = true) := by
    simpa [neg3, unit239] using c483
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, neg0] using c576
  have unit127 : (z 127 = true) := by
    simpa [unit183, neg0, neg5] using c628
  have unit124 : (z 124 = true) := by
    simpa [neg7, neg0, unit183, neg6] using c2923
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg7, neg0, unit183, neg6] using c2917
  have unit180 : (z 180 = true) := by
    simpa [neg0, neg3, unit183, neg6, neg7] using c3045
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c525
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit126, unit127] using c568
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit237, unit181] using c431
  have unit236 : (z 236 = true) := by
    simpa [neg2, neg3, unit180] using c435
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit125, unit124, unit181] using c474
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit236, unit180] using c381
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, unit179, unit237] using c388
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit123, unit124] using c418
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit123] using c367
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c334
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit235, unit121, unit179] using c330
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit235, neg1, unit292] using c345
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c283
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c276
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  have unit289 : (z 289 = true) := by
    simpa [neg15, unit291, unit233] using c243
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit176, unit234, unit233] using c237
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c184
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit232, unit290, unit289] using c195
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c133
  simpa [neg15, unit286, unit288, unit230] using c91

theorem derive57_3077 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c142 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c89 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    : (z 288 = true) ∨ ¬ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg1] using c2858
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, neg1] using c142
  simpa [unit287, unit286, neg0] using c89

theorem derive57_3078 (z : ℕ → Bool)
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c480 : (z 238 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c27 : (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 173 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2737 : (z 226 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1185 : (z 309 = true) ∨ (z 251 = true) ∨ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1182 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c2684 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c2929 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1348 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 311 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2585 : (z 337 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 223 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2531 : (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 223 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2480 : (z 278 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c1517 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2278 : (z 160 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c1648 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 317 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2193 : (z 344 = true) ∨ (z 328 = true) ∨ (z 330 = true) ∨ ¬ (z 272 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1993 : (z 343 = true) ∨ (z 324 = true) ∨ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2030 : (z 269 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2971 : (z 210 = true) ∨ ¬ (z 266 = true) ∨ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 263 = true) ∨ (z 199 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    : ¬ (z 236 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 233 = true) ∨ (z 342 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) ∨ (z 286 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit341 : (z 341 = true) := by
    simpa [neg3, neg6] using c2841
  have unit231 : (z 231 = true) := by
    simpa [neg4, neg5] using c134
  have unit345 : (z 345 = true) := by
    simpa [neg19, neg21] using c45
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg18, unit345] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg18] using c1041
  have unit308 : (z 308 = true) := by
    simpa [neg18, unit306] using c1091
  have unit180 : (z 180 = true) := by
    simpa [neg12, neg8, neg0] using c437
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg7, neg0] using c334
  have unit179 : (z 179 = true) := by
    simpa [neg7, neg0, neg8] using c386
  have unit181 : (z 181 = true) := by
    simpa [unit180, neg10] using c476
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg12, unit180, neg10] using c480
  have unit176 : (z 176 = true) := by
    simpa [unit234, neg2, neg5] using c237
  have unit178 : (z 178 = true) := by
    simpa [unit179, neg0, unit180] using c381
  have unit125 : (z 125 = true) := by
    simpa [neg11, neg10, unit181] using c529
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit178] using c276
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit234, unit176, unit178] using c280
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, neg10] using c523
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg7, unit177, unit179] using c330
  have unit175 : (z 175 = true) := by
    simpa [unit176, neg2, unit177] using c231
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg5, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, unit176] using c224
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, neg9, neg15] using c673
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg4, unit174] using c79
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, neg9] using c718
  have unit228 : (z 228 = true) := by
    simpa [unit172, neg1, unit173] using c27
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg6, unit172, neg4] using c34
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, neg14] using c823
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg3, unit228, neg1] using c2838
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, unit173] using c72
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c868
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, neg3, unit341] using c2795
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit115, unit116] using c14
  have unit191 : (z 191 = true) := by
    simpa [unit133, neg13, neg16] using c929
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg20, unit134, neg13] using c980
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg19, unit283, unit341] using c2746
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit227 : (z 227 = true) := by
    simpa [unit171, unit228, unit172] using c2828
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, neg20, neg17] using c1036
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit284, unit170, unit228] using c2780
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, neg17] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit195 : (z 195 = true) := by
    simpa [unit251, unit193, unit137] using c1127
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit226, unit284, unit283] using c2737
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, neg18, unit308] using c1144
  have unit253 : (z 253 = true) := by
    simpa [unit309, unit251, unit195] using c1185
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit252, unit194] using c1182
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c2684
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit311 : (z 311 = true) := by
    simpa [neg19, unit309, unit253] using c1243
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit252, unit306, unit196, unit305] using c2929
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit281, unit339, unit338] using c2645
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit223 : (z 223 = true) := by
    simpa [unit281, unit225, unit167] using c2627
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, unit196, unit252] using c1238
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit313, unit345, unit311] using c1348
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg19, unit280, unit338] using c2596
  have unit279 : (z 279 = true) := by
    simpa [unit337, unit281, unit223] using c2585
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit254, unit140, unit196] using c1280
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit336, unit222, unit280] using c2538
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit279, unit223] using c2531
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, unit336, unit335] using c2495
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit278, unit164, unit222] using c2480
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit199, unit255, unit256] using c1386
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit257, unit313, unit314] using c1444
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit142, unit143, unit200] using c1423
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit315, unit314] using c1492
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit144, unit143] using c1468
  have unit202 : (z 202 = true) := by
    simpa [unit144, unit201, unit200] using c1479
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit144] using c1517
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit218] using c2324
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit217 : (z 217 = true) := by
    simpa [unit275, unit219, unit161] using c2327
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit145, unit146, unit203] using c1573
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit216 : (z 216 = true) := by
    simpa [unit160, unit217, unit218] using c2278
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit318 : (z 318 = true) := by
    simpa [neg21, unit316, unit260] using c1593
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c1618
  have unit205 : (z 205 = true) := by
    simpa [unit147, unit204, unit203] using c1629
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit272 : (z 272 = true) := by
    simpa [unit330, unit274, unit216] using c2235
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit345, unit317] using c1648
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit206 : (z 206 = true) := by
    simpa [unit148, unit205, unit204] using c1679
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit328 : (z 328 = true) := by
    simpa [neg21, unit330, unit272] using c2193
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit215] using c2174
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg19, unit262, unit318] using c1696
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit320, unit206, unit262] using c1738
  have unit327 : ¬ (z 327 = true) := by
    simpa [neg19, unit271, unit329] using c2146
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit320, unit319] using c1742
  have unit322 : (z 322 = true) := by
    simpa [unit321, unit320] using c1791
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c1784
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c1833
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit327, unit328] using c2092
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit265, unit321, unit322] using c1844
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg21, unit266, unit322] using c1896
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg19, unit324, unit326] using c1993
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit269, unit155, unit213] using c2030
  have unit210 : (z 210 = true) := by
    simpa [unit266, unit265, unit323, unit268, unit202, unit259, unit263, unit199, unit261, unit262] using c2971
  simpa [unit211, unit210, unit212] using c1976

theorem derive57_3079 (z : ℕ → Bool)
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c3078 : ¬ (z 236 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 233 = true) ∨ (z 342 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true) ∨ (z 286 = true) ∨ (z 235 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    : (z 291 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit292 : (z 292 = true) := by
    simpa [neg5, neg6] using c391
  have unit345 : (z 345 = true) := by
    simpa [neg14, neg16] using c45
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, unit292] using c292
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg14, neg0, neg5] using c343
  have unit289 : (z 289 = true) := by
    simpa [unit290, neg0] using c241
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit230 : (z 230 = true) := by
    simpa [unit286, unit287, unit288] using c92
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit232] using c134
  have unit233 : (z 233 = true) := by
    simpa [unit232, unit289, unit231] using c190
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit229, unit233, unit342, unit230, unit232, unit286, unit235, neg1, neg2, neg3, neg4, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16] using c3078
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg6, unit236, neg7] using c435
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c333
  have unit177 : (z 177 = true) := by
    simpa [unit235, unit234, unit233] using c287
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit290, unit232, unit234] using c238
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit234] using c281
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c375
  simpa [unit178, unit177, unit179] using c326

theorem derive57_3080 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3071 : ¬ (z 300 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ (z 248 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c3072 : ¬ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 244 = true) ∨ (z 300 = true))
    (c3073 : (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c3074 : ¬ (z 238 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 240 = true) ∨ (z 296 = true) ∨ (z 241 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c3076 : ¬ (z 184 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 185 = true) ∨ (z 242 = true) ∨ ¬ (z 186 = true) ∨ (z 297 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c3079 : (z 291 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 182 = true) ∨ (z 183 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 238 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c388 : (z 293 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    : ¬ (z 185 = true) ∨ (z 247 = true) ∨ ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit345 : (z 345 = true) := by
    simpa [neg4, neg6] using c45
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg3, unit345, neg4, neg5] using c3071
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg3, unit345] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg3] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg5, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit244 : (z 244 = true) := by
    simpa [unit300, neg2, unit302] using c794
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg2] using c742
  have unit245 : (z 245 = true) := by
    simpa [unit303, unit302, neg2] using c845
  have unit243 : (z 243 = true) := by
    simpa [unit244, neg2, unit245] using c789
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit189 : (z 189 = true) := by
    simpa [neg1, unit246, unit245] using c887
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit189, unit243, unit299, unit244, unit300] using c3072
  have unit186 : (z 186 = true) := by
    simpa [unit241, unit189, unit243, unit245, unit244] using c3073
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit300, unit186, unit244] using c738
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c633
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit241, unit299, unit298] using c645
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c592
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c541
  have unit249 : (z 249 = true) := by
    simpa [neg5, neg1] using c983
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, neg0] using c732
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit189] using c826
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, unit240, unit296, unit241] using c3074
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit238, unit296, unit295] using c495
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c442
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c391
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit293, unit294, unit238, unit190, neg0, unit242, unit186, unit297, unit241, unit189, unit249, neg3, neg4, neg5, neg6] using c3076
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, neg0] using c626
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit128 : (z 128 = true) := by
    simpa [unit184, neg0, unit186] using c678
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit183, unit241, unit240] using c587
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c483
  have unit291 : (z 291 = true) := by
    simpa [unit237, unit128, unit182, unit183, unit293, unit294, unit238, unit190, unit188, neg0, unit189, unit249, neg3, neg4, neg5, neg6] using c3079
  have unit235 : (z 235 = true) := by
    simpa [unit293, unit292, unit291] using c345
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit293, unit235, unit237] using c388
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit237] using c384
  have unit180 : (z 180 = true) := by
    simpa [unit238, unit237, unit236] using c437
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit237] using c431
  simpa [unit181, unit180, unit182] using c476

theorem derive57_3081 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3071 : ¬ (z 300 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ (z 248 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c3072 : ¬ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 244 = true) ∨ (z 300 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c3073 : (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3080 : ¬ (z 185 = true) ∨ (z 247 = true) ∨ ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c585 : (z 297 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 183 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c447 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 295 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c282 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 176 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1143 : (z 344 = true) ∨ (z 307 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true))
    (c3030 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ (z 248 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c226 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1198 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 308 = true))
    (c2999 : ¬ (z 309 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 308 = true) ∨ (z 307 = true) ∨ ¬ (z 311 = true) ∨ (z 343 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c183 : (z 232 = true) ∨ (z 231 = true) ∨ (z 233 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c135 : (z 288 = true) ∨ (z 230 = true) ∨ (z 232 = true) ∨ ¬ (z 174 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c1338 : (z 312 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1481 : (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 202 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1526 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 203 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2636 : (z 224 = true) ∨ (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 282 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1575 : (z 203 = true) ∨ (z 202 = true) ∨ (z 204 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1631 : (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 205 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c2547 : (z 335 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 337 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1676 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1785 : (z 321 = true) ∨ (z 263 = true) ∨ (z 265 = true) ∨ ¬ (z 207 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2446 : (z 343 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1781 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 208 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c2388 : (z 333 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2292 : (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c1948 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 323 = true))
    (c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true))
    (c2241 : (z 330 = true) ∨ (z 329 = true) ∨ (z 331 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1990 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    : (z 247 = true) ∨ ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit345 : (z 345 = true) := by
    simpa [neg3, neg5] using c45
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg2, unit345, neg3, neg4] using c3071
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg1] using c742
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg2, unit345] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg2] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg4, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit244 : (z 244 = true) := by
    simpa [unit300, neg1, unit302] using c794
  have unit245 : (z 245 = true) := by
    simpa [unit303, unit302, neg1] using c845
  have unit243 : (z 243 = true) := by
    simpa [unit244, neg1, unit245] using c789
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit308 : (z 308 = true) := by
    simpa [neg2, unit306] using c1091
  have unit249 : (z 249 = true) := by
    simpa [neg4, neg0] using c983
  have unit189 : (z 189 = true) := by
    simpa [neg0, unit246, unit245] using c887
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit189, unit243, unit299, unit244, unit300] using c3072
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit241, unit299, unit298] using c645
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c592
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c541
  have unit186 : (z 186 = true) := by
    simpa [unit241, unit189, unit243, unit245, unit244] using c3073
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit300, unit186, unit244] using c738
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c633
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3080
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c676
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c625
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit184, unit183, unit240] using c582
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit239 : (z 239 = true) := by
    simpa [unit297, unit241, unit183] using c585
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c526
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit238 : (z 238 = true) := by
    simpa [unit182, unit239, unit240] using c536
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, unit239] using c486
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c475
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit294 : (z 294 = true) := by
    simpa [neg3, unit296, unit238] using c493
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit294, unit238] using c439
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit181, unit180, unit237] using c432
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit345, unit295] using c447
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg5, unit236, unit294] using c396
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit293, unit237] using c389
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit179, unit180] using c376
  have unit250 : (z 250 = true) := by
    simpa [unit306, neg4, unit192] using c1035
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c342
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit179] using c325
  have unit234 : (z 234 = true) := by
    simpa [unit178, unit235, unit236] using c336
  have unit251 : (z 251 = true) := by
    simpa [unit193, unit250, unit249] using c1087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit178, unit177, unit234] using c282
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit291, unit177, unit235] using c288
  have unit309 : (z 309 = true) := by
    simpa [neg5, neg2, unit251] using c1143
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit308, neg4] using c3030
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit176, unit177] using c226
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit233, unit291, unit290] using c245
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit233, unit234] using c234
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit345, unit308] using c1198
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit250, unit308, neg2, neg3] using c2999
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit176] using c175
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, unit290] using c192
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit233] using c183
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit175, unit174, unit231] using c132
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c141
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit232, unit174] using c135
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit255 : (z 255 = true) := by
    simpa [unit197, unit254, unit253] using c1287
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit173, unit174] using c74
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg3, unit229, unit287] using c42
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit312, unit198, unit254] using c1338
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg3, neg5, unit345] using c2864
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg3, unit339, unit341] using c2743
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit200, unit201, unit258] using c1481
  have unit317 : (z 317 = true) := by
    simpa [neg3, unit315, unit259] using c1543
  have unit281 : (z 281 = true) := by
    simpa [unit339, unit283, unit225] using c2685
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg5, unit260, unit316] using c1596
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit202, unit201] using c1526
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit280 : (z 280 = true) := by
    simpa [unit224, unit281, unit282] using c2636
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit318, unit317] using c1642
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit318] using c1691
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit202] using c1575
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit279 : (z 279 = true) := by
    simpa [unit223, unit280, unit281] using c2586
  have unit336 : (z 336 = true) := by
    simpa [neg3, unit338, unit280] using c2593
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit318, unit204, unit260] using c1638
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit203, unit204, unit261] using c1631
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit345, unit337] using c2547
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c1684
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit204] using c1676
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit205] using c1725
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit334 : ¬ (z 334 = true) := by
    simpa [neg5, unit278, unit336] using c2496
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit263, unit319, unit320] using c1744
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c1733
  have unit265 : (z 265 = true) := by
    simpa [unit321, unit263, unit207] using c1785
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg3, unit277, unit335] using c2446
  have unit276 : (z 276 = true) := by
    simpa [unit220, unit277, unit278] using c2436
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit321, unit320] using c1792
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit206, unit207, unit264] using c1781
  have unit323 : (z 323 = true) := by
    simpa [neg3, unit321, unit265] using c1843
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit333, unit219, unit277] using c2388
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit266 : (z 266 = true) := by
    simpa [unit208, unit265, unit264] using c1837
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c1826
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit324 : (z 324 = true) := by
    simpa [neg5, unit322, unit266] using c1893
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit323, unit265] using c1890
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c1875
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit331, unit332] using c2292
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit325 : (z 325 = true) := by
    simpa [unit324, unit345, unit323] using c1948
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit324, unit266] using c1940
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit209, unit210, unit267] using c1931
  have unit329 : (z 329 = true) := by
    simpa [unit330, unit331] using c2241
  have unit272 : (z 272 = true) := by
    simpa [unit330, unit274, unit216] using c2235
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg3, unit268, unit324] using c1996
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit325, unit267] using c1990
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit211, unit210] using c1976
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit326, unit325] using c2042
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit327, unit269, unit271] using c2088
  simpa [unit212, unit211, unit213] using c2025

theorem derive57_3082 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3071 : ¬ (z 300 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ (z 248 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3081 : (z 247 = true) ∨ ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c686 : (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 243 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c639 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 242 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c597 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 298 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c395 : (z 236 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit345 : (z 345 = true) := by
    simpa [neg2, neg4] using c45
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg1, unit345, neg2, neg3] using c3071
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg1, unit345] using c3070
  have unit305 : (z 305 = true) := by
    simpa [unit306, neg1] using c1041
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg3, unit306, unit305] using c995
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit305] using c942
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit244 : (z 244 = true) := by
    simpa [unit300, neg0, unit302] using c794
  have unit245 : (z 245 = true) := by
    simpa [unit303, unit302, neg0] using c845
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg0] using c742
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit243 : (z 243 = true) := by
    simpa [unit244, neg0, unit245] using c789
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3081
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit303, unit245, unit247] using c888
  have unit190 : (z 190 = true) := by
    simpa [neg3, unit247, unit246] using c937
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c876
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c825
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit244] using c782
  have unit242 : (z 242 = true) := by
    simpa [unit186, unit243, unit244] using c736
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c726
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c675
  have unit241 : (z 241 = true) := by
    simpa [unit185, unit242, unit243] using c686
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, unit241] using c632
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit298, unit242] using c639
  have unit297 : (z 297 = true) := by
    simpa [neg2, unit299, unit241] using c643
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit297, unit241] using c589
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c576
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit345, unit298] using c597
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit296, unit240] using c539
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg4, unit239, unit297] using c546
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c525
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg2, unit238, unit296] using c496
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit295, unit181, unit239] using c488
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit238] using c482
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c426
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c434
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c383
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c375
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit236, unit294, unit293] using c395
  have unit234 : (z 234 = true) := by
    simpa [unit292, unit236, unit178] using c335
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg2, unit235, unit293] using c346
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit179, unit178, unit235] using c332
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit233 : (z 233 = true) := by
    simpa [unit177, unit234, unit235] using c286
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit289 : (z 289 = true) := by
    simpa [neg4, unit291, unit233] using c243
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg2, unit232, unit290] using c196
  simpa [unit288, unit289] using c3077

theorem derive57_3083 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3082 : ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    : (z 344 = true) ∨ (z 304 = true) ∨ (z 248 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit345 : (z 345 = true) := by
    simpa [neg4, neg0] using c45
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, neg4, neg2, neg0] using c3082
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg1, unit345] using c3069
  simpa [neg0, unit301, unit303, neg5] using c843

theorem derive57_3084 (z : ℕ → Bool)
    (c248 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 289 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c96 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 286 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg2, neg0, neg1] using c248
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit289, neg0] using c192
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg1, unit286] using c96
  simpa [unit288, unit287, unit289] using c141

theorem derive57_3088 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c635 : (z 298 = true) ∨ (z 240 = true) ∨ (z 242 = true) ∨ ¬ (z 184 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c489 : (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 239 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c339 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 236 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true))
    (c297 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 292 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    : ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit345 : (z 345 = true) := by
    simpa [neg5, neg8] using c45
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg1, neg0] using c592
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg8, unit298, neg3] using c693
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, neg2] using c684
  have unit187 : (z 187 = true) := by
    simpa [unit243, neg4, neg6] using c786
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg7, neg6, unit187] using c832
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, neg4] using c782
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c726
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c675
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, neg2] using c632
  have unit240 : (z 240 = true) := by
    simpa [unit298, unit242, unit184] using c635
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c576
  have unit239 : (z 239 = true) := by
    simpa [unit183, unit240, neg2] using c586
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c525
  have unit238 : (z 238 = true) := by
    simpa [unit239, neg0, unit240] using c539
  have unit295 : (z 295 = true) := by
    simpa [neg8, neg1, unit239] using c543
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit238] using c482
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg5, unit238, neg0] using c496
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit295, unit239] using c489
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c442
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c426
  have unit236 : (z 236 = true) := by
    simpa [unit180, unit237, unit238] using c436
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c391
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c375
  have unit235 : (z 235 = true) := by
    simpa [unit179, unit236, unit237] using c386
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit292, unit236] using c339
  have unit291 : (z 291 = true) := by
    simpa [neg5, unit293, unit235] using c343
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit179, unit178, unit235] using c332
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit291, unit235] using c289
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit345, unit292] using c297
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c276
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg8, unit233, unit291] using c246
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c225
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg5, unit232, unit290] using c196
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit289, unit175, unit233] using c188
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c141
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c134
  simpa [unit230, unit288, unit287, unit286] using c93

theorem derive57_3089 (z : ℕ → Bool)
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c3088 : ¬ (z 296 = true) ∨ (z 297 = true) ∨ ¬ (z 241 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c690 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 241 = true))
    (c639 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 242 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c1146 : (z 344 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c297 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 292 = true))
    (c1296 : (z 344 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c186 : (z 175 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c136 : (z 174 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c1498 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 314 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c35 : (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 230 = true))
    (c42 : (z 343 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2864 : ¬ (z 339 = true) ∨ (z 288 = true) ∨ (z 289 = true) ∨ (z 342 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2791 : (z 341 = true) ∨ (z 340 = true) ∨ (z 342 = true))
    (c2692 : (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2743 : (z 343 = true) ∨ (z 339 = true) ∨ (z 341 = true) ∨ ¬ (z 283 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2876 : ¬ (z 284 = true) ∨ ¬ (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true) ∨ (z 342 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c1791 : (z 321 = true) ∨ (z 320 = true) ∨ (z 322 = true))
    (c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1890 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2539 : (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 280 = true))
    (c2547 : (z 335 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 337 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2496 : (z 344 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2043 : (z 344 = true) ∨ (z 325 = true) ∨ (z 327 = true) ∨ ¬ (z 269 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2446 : (z 343 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2098 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 326 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2140 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    : ¬ (z 241 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg3, neg5] using c1042
  have unit303 : (z 303 = true) := by
    simpa [neg6, unit305, neg8] using c943
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg10, neg7, unit303] using c846
  have unit299 : (z 299 = true) := by
    simpa [neg1, unit301] using c741
  have unit345 : (z 345 = true) := by
    simpa [neg6, neg10] using c45
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg6, neg0, unit299] using c646
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, neg0, neg1, neg2, neg6, neg7, neg9, neg10] using c3088
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c541
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit242 : (z 242 = true) := by
    simpa [neg1, unit299, unit298] using c695
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg1, unit242, neg2] using c738
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit299, neg0] using c690
  have unit240 : (z 240 = true) := by
    simpa [neg0, unit298, unit242] using c639
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit301, unit243, neg7] using c788
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c725
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg9, unit188] using c876
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit242] using c682
  have unit191 : (z 191 = true) := by
    simpa [unit190, neg9] using c925
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c626
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, neg4] using c981
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, neg8] using c988
  have unit239 : (z 239 = true) := by
    simpa [unit183, unit240, neg0] using c586
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit296, unit182, unit240] using c538
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit239] using c532
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg4] using c1034
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit238, unit296, unit295] using c495
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c484
  have unit236 : (z 236 = true) := by
    simpa [unit238, unit239] using c3018
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c476
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg3, neg5] using c1094
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c442
  have unit292 : (z 292 = true) := by
    simpa [neg10, unit294, unit236] using c393
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c425
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg10, unit251, neg5] using c1146
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit236] using c382
  have unit235 : (z 235 = true) := by
    simpa [unit293, unit237, unit179] using c385
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit253 : (z 253 = true) := by
    simpa [unit195, unit252, unit251] using c1187
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit234 : (z 234 = true) := by
    simpa [unit178, unit235, unit236] using c336
  have unit291 : (z 291 = true) := by
    simpa [neg6, unit293, unit235] using c343
  have unit254 : (z 254 = true) := by
    simpa [unit196, unit253, unit252] using c1237
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit254] using c1281
  have unit311 : (z 311 = true) := by
    simpa [neg6, unit309, unit253] using c1243
  have unit233 : (z 233 = true) := by
    simpa [unit177, unit234, unit235] using c286
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit345, unit292] using c297
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg10, unit254, unit310] using c1296
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit256 : (z 256 = true) := by
    simpa [unit198, unit255, unit254] using c1337
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg10, unit233, unit291] using c246
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit233] using c232
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit312, unit311] using c1342
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit312] using c1391
  have unit257 : (z 257 = true) := by
    simpa [unit199, unit256, unit255] using c1387
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg6, unit232, unit290] using c196
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c176
  have unit231 : (z 231 = true) := by
    simpa [unit175, unit232, unit233] using c186
  have unit315 : (z 315 = true) := by
    simpa [neg10, unit313, unit257] using c1443
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit289] using c141
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit230 : (z 230 = true) := by
    simpa [unit174, unit231, unit232] using c136
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit345, unit314] using c1498
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit286, unit230] using c35
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg6, unit229, unit287] using c42
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg6, unit259, unit315] using c1546
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c1525
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit342, unit286] using c2842
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit288, unit289, unit342, neg6, neg10, unit345] using c2864
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg10, unit260, unit316] using c1596
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit260] using c1581
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit317, unit203, unit259] using c1588
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit203] using c1626
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit284 : (z 284 = true) := by
    simpa [unit228, unit285, unit229] using c2836
  have unit340 : (z 340 = true) := by
    simpa [unit341, unit342] using c2791
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit339, unit340] using c2692
  have unit283 : ¬ (z 283 = true) := by
    simpa [neg6, unit339, unit341] using c2743
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit317] using c1641
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c1634
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit261] using c1683
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit204] using c1675
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit205, unit206, unit263] using c1731
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit284, unit283, unit285, unit229, unit342] using c2876
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit262, unit318, unit319] using c1694
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg10, unit263, unit319] using c1746
  have unit264 : (z 264 = true) := by
    simpa [unit320, unit262, unit206] using c1735
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit207, unit206] using c1776
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit322 : (z 322 = true) := by
    simpa [unit321, unit320] using c1791
  have unit265 : (z 265 = true) := by
    simpa [unit207, unit264, unit263] using c1787
  have unit266 : (z 266 = true) := by
    simpa [unit208, unit265, unit264] using c1837
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit207] using c1825
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit225, unit224, unit281] using c2632
  have unit323 : (z 323 = true) := by
    simpa [neg6, unit321, unit265] using c1843
  have unit324 : ¬ (z 324 = true) := by
    simpa [neg10, unit266, unit322] using c1896
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit323, unit265] using c1890
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit266] using c1881
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : (z 336 = true) := by
    simpa [neg6, unit338, unit280] using c2593
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit324, unit323] using c1942
  have unit268 : (z 268 = true) := by
    simpa [unit210, unit267, unit266] using c1937
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit278 : (z 278 = true) := by
    simpa [unit279, unit336, unit280] using c2539
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit345, unit337] using c2547
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit222, unit221, unit278] using c2482
  have unit326 : (z 326 = true) := by
    simpa [unit325, unit324] using c1991
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c1975
  have unit269 : (z 269 = true) := by
    simpa [unit211, unit268, unit267] using c1987
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit211, unit212, unit269] using c2031
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit334 : ¬ (z 334 = true) := by
    simpa [neg10, unit278, unit336] using c2496
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit327 : (z 327 = true) := by
    simpa [neg10, unit325, unit269] using c2043
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit326, unit268] using c2040
  have unit271 : (z 271 = true) := by
    simpa [unit213, unit270, unit269] using c2087
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c2076
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg6, unit277, unit335] using c2446
  have unit276 : (z 276 = true) := by
    simpa [unit220, unit277, unit278] using c2436
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit328 : (z 328 = true) := by
    simpa [unit327, unit345, unit326] using c2098
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg6, unit271, unit327] using c2146
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit328, unit270] using c2140
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c2125
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit274] using c2234
  simpa [unit329, unit215, unit271, unit273] using c2188

theorem derive57_3090 (z : ℕ → Bool)
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    : ¬ (z 240 = true) ∨ ¬ (z 239 = true) ∨ (z 296 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg3, neg0] using c634
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg3, neg0, neg1] using c590
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit242, neg5, neg4] using c695
  simpa [unit297, neg2, unit298] using c591

theorem derive57_3091 (z : ℕ → Bool)
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg1, neg0, neg2] using c689
  simpa [unit243, neg0, neg3] using c734

theorem derive57_3092 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c897 : (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 304 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c3089 : ¬ (z 241 = true) ∨ (z 300 = true) ∨ ¬ (z 244 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c3091 : ¬ (z 242 = true) ∨ (z 241 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 244 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c788 : (z 301 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 304 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit345 : (z 345 = true) := by
    simpa [neg3, neg7] using c45
  have unit245 : (z 245 = true) := by
    simpa [neg6, neg4, neg5] using c886
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg7, neg1, neg0] using c996
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, neg2] using c1042
  have unit303 : (z 303 = true) := by
    simpa [neg3, unit305, neg5] using c943
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit345, neg0] using c897
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg7, unit245, unit303] using c846
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit302, neg4] using c839
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg3, unit244, unit302] using c796
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit301] using c741
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit300, unit244, unit306, neg1, neg2, neg3, unit245, neg5, neg6, neg7] using c3089
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit299, unit244] using c3091
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit301, unit243, unit245] using c788
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit243, unit244] using c736
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg6] using c825
  simpa [unit187, unit186, unit188] using c776

theorem derive57_3093 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c3092 : ¬ (z 304 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c447 : (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 295 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c336 : (z 178 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c243 : (z 344 = true) ∨ (z 289 = true) ∨ (z 291 = true) ∨ ¬ (z 233 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit345 : (z 345 = true) := by
    simpa [neg2, neg6] using c45
  have unit245 : (z 245 = true) := by
    simpa [neg5, neg3, neg4] using c886
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c3092
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit304, neg3, neg0] using c938
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit345] using c3069
  have unit188 : (z 188 = true) := by
    simpa [neg5, unit190] using c875
  have unit302 : (z 302 = true) := by
    simpa [unit303, unit304] using c891
  have unit301 : (z 301 = true) := by
    simpa [neg6, unit303, unit245] using c843
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg5, unit188, unit245] using c832
  have unit244 : (z 244 = true) := by
    simpa [unit245, unit302, neg3] using c839
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg2, unit244, unit302] using c796
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, unit301] using c742
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit301, unit245] using c789
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c776
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  have unit242 : (z 242 = true) := by
    simpa [unit186, unit243, unit244] using c736
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c725
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit299, unit185, unit243] using c688
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit242] using c682
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit241, unit299, unit298] using c645
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c634
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c626
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c592
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit241] using c583
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit239] using c532
  have unit238 : (z 238 = true) := by
    simpa [unit296, unit240, unit182] using c535
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c541
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, unit239] using c486
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c476
  have unit294 : (z 294 = true) := by
    simpa [neg2, unit296, unit238] using c493
  have unit236 : (z 236 = true) := by
    simpa [unit180, unit237, unit238] using c436
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c425
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit345, unit295] using c447
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg6, unit236, unit294] using c396
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit293, unit237] using c389
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit236] using c382
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit292, unit293] using c342
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292] using c291
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit234 : (z 234 = true) := by
    simpa [unit178, unit235, unit236] using c336
  have unit233 : (z 233 = true) := by
    simpa [unit177, unit234, unit235] using c286
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, unit234] using c239
  have unit289 : (z 289 = true) := by
    simpa [neg6, unit291, unit233] using c243
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg2, unit232, unit290] using c196
  simpa [unit288, unit289] using c3077

theorem derive57_3094 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3093 : ¬ (z 248 = true) ∨ ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c3069 : ¬ (z 303 = true) ∨ (z 304 = true) ∨ ¬ (z 345 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    : ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit345 : (z 345 = true) := by
    simpa [neg1, neg5] using c45
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3093
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit248, neg3, neg2] using c940
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit304, unit345] using c3069
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  simpa [unit306, unit305, neg0] using c1042

theorem derive57_3095 (z : ℕ → Bool)
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true))
    (c747 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 301 = true))
    (c689 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 243 = true))
    : ¬ (z 244 = true) ∨ (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit243 : (z 243 = true) := by
    simpa [neg0, neg3, neg6] using c789
  have unit300 : (z 300 = true) := by
    simpa [neg5, neg2, neg0] using c793
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit300, neg0] using c739
  have unit299 : (z 299 = true) := by
    simpa [unit300, neg4, neg3] using c747
  simpa [neg1, unit242, unit299, unit243] using c689

theorem derive57_3096 (z : ℕ → Bool)
    (c3095 : ¬ (z 244 = true) ∨ (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    : (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3095
  have unit188 : (z 188 = true) := by
    simpa [unit244, neg5, neg6] using c836
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, neg5] using c784
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit244, neg1, neg2] using c795
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg7, unit188, neg5] using c832
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg2] using c742
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c776
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit299, neg0, unit243] using c685
  simpa [unit186, unit185, unit187] using c725

theorem derive57_3097 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3096 : (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) ∨ (z 189 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c639 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 242 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c682 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 184 = true))
    (c597 : (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 298 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c539 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 240 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c339 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 236 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit345 : (z 345 = true) := by
    simpa [neg3, neg7] using c45
  have unit241 : (z 241 = true) := by
    simpa [neg1, neg2, unit345, neg3, neg4, neg5, neg6] using c3096
  have unit188 : (z 188 = true) := by
    simpa [neg0, neg4, neg5] using c836
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg0, neg4] using c784
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg0, neg1, neg2] using c795
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg6, unit188, neg4] using c832
  have unit242 : (z 242 = true) := by
    simpa [unit243, neg0] using c733
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg2] using c742
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c776
  have unit298 : (z 298 = true) := by
    simpa [neg7, unit300, unit242] using c693
  have unit185 : (z 185 = true) := by
    simpa [unit243, unit242, unit241] using c687
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit298, unit242] using c639
  have unit297 : (z 297 = true) := by
    simpa [neg3, unit299, unit241] using c643
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit186, unit185, unit242] using c682
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit345, unit298] using c597
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit297, unit241] using c589
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg7, unit239, unit297] using c546
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c626
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c575
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit296, unit240] using c539
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit295, unit296] using c492
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit183, unit182, unit239] using c532
  have unit237 : (z 237 = true) := by
    simpa [unit181, unit238, unit239] using c486
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c476
  have unit236 : (z 236 = true) := by
    simpa [unit180, unit237, unit238] using c436
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit181] using c425
  have unit292 : (z 292 = true) := by
    simpa [neg7, unit294, unit236] using c393
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit293, unit237] using c389
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, unit236] using c382
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg3, unit235, unit293] using c346
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit292, unit236] using c339
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit178, unit179] using c326
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit290, unit176, unit234] using c238
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  simpa [unit232, unit290, unit289, unit288] using c195

theorem derive57_3098 (z : ℕ → Bool)
    (c886 : (z 189 = true) ∨ (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3094 : ¬ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c3070 : ¬ (z 306 = true) ∨ (z 307 = true) ∨ ¬ (z 345 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c3082 : ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c3096 : (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) ∨ (z 189 = true))
    (c3097 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true))
    (c747 : (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 301 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c646 : (z 343 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c638 : (z 298 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1037 : (z 192 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c2946 : (z 252 = true) ∨ ¬ (z 196 = true) ∨ (z 313 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 249 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 344 = true) ∨ ¬ (z 345 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c393 : (z 344 = true) ∨ (z 292 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1342 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c346 : (z 343 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c332 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 177 = true))
    (c339 : (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 236 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c286 : (z 177 = true) ∨ (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 235 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c236 : (z 176 = true) ∨ (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 234 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c136 : (z 174 = true) ∨ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c147 : (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 289 = true))
    (c87 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 231 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1625 : (z 204 = true) ∨ (z 203 = true) ∨ (z 205 = true))
    (c2841 : (z 342 = true) ∨ (z 341 = true) ∨ (z 286 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2834 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2795 : (z 284 = true) ∨ (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 340 = true))
    (c1681 : (z 204 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 206 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2735 : (z 340 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 226 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c2691 : (z 339 = true) ∨ (z 338 = true) ∨ (z 340 = true))
    (c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2643 : (z 344 = true) ∨ (z 337 = true) ∨ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c2542 : (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2536 : (z 222 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1948 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 323 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c1996 : (z 343 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1990 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c2439 : (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 278 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2143 : (z 343 = true) ∨ (z 327 = true) ∨ (z 329 = true) ∨ ¬ (z 271 = true))
    (c2140 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2190 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 271 = true))
    : (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit245 : (z 245 = true) := by
    simpa [neg3, neg1, neg2] using c886
  have unit345 : (z 345 = true) := by
    simpa [neg0, neg4] using c45
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3094
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit307, unit345] using c3070
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit305 : (z 305 = true) := by
    simpa [unit306, unit307] using c1041
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg0, neg2, unit305] using c946
  have unit301 : (z 301 = true) := by
    simpa [neg4, unit303, unit245] using c843
  have unit248 : (z 248 = true) := by
    simpa [unit301, unit307, neg0, neg4] using c3082
  have unit304 : (z 304 = true) := by
    simpa [neg4, unit306, unit248] using c993
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, neg2] using c990
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c892
  have unit241 : (z 241 = true) := by
    simpa [unit302, unit301, unit345, neg0, unit245, neg1, neg3] using c3096
  have unit244 : (z 244 = true) := by
    simpa [unit302, unit301, neg0, unit245, neg1, neg3, neg4] using c3097
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit302, unit244, neg1] using c838
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit301, unit245] using c789
  have unit300 : (z 300 = true) := by
    simpa [neg0, unit302, unit244] using c793
  have unit187 : (z 187 = true) := by
    simpa [unit188, neg3] using c825
  have unit190 : (z 190 = true) := by
    simpa [neg3, unit188] using c875
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit188, unit187, unit244] using c782
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit300, unit244] using c739
  have unit299 : (z 299 = true) := by
    simpa [unit300, unit345, unit301] using c747
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c726
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg3, unit190, neg2] using c931
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg4, unit242, unit300] using c696
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg0, unit241, unit299] using c646
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c675
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c976
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit296 : (z 296 = true) := by
    simpa [unit297, unit298] using c591
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, unit241] using c632
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit298, unit184, unit242] using c638
  have unit250 : (z 250 = true) := by
    simpa [unit192, unit249, unit248] using c1037
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c576
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c584
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c533
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit183] using c525
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit239, unit297, unit296] using c545
  have unit237 : (z 237 = true) := by
    simpa [unit295, unit239, unit181] using c485
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit238] using c482
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg0, unit238, unit296] using c496
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit293 : (z 293 = true) := by
    simpa [unit294, unit295] using c441
  have unit236 : (z 236 = true) := by
    simpa [unit180, unit237, unit238] using c436
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c426
  have unit313 : (z 313 = true) := by
    simpa [unit252, unit196, unit308, unit249, unit307, neg0, neg4, unit345] using c2946
  have unit311 : (z 311 = true) := by
    simpa [neg0, unit309, unit253] using c1243
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit292 : (z 292 = true) := by
    simpa [neg4, unit294, unit236] using c393
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit293, unit237] using c389
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit180] using c375
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit313] using c1342
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg0, unit235, unit293] using c346
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit179, unit178, unit235] using c332
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit292, unit236] using c339
  have unit256 : (z 256 = true) := by
    simpa [unit198, unit255, unit254] using c1337
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c292
  have unit233 : (z 233 = true) := by
    simpa [unit177, unit234, unit235] using c286
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c276
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg0, unit256, unit312] using c1396
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, unit256] using c1381
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  have unit232 : (z 232 = true) := by
    simpa [unit176, unit233, unit234] using c236
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c225
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit176, unit175, unit232] using c182
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg4, unit257, unit313] using c1446
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit258 : (z 258 = true) := by
    simpa [unit200, unit257, unit256] using c1437
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit289] using c2858
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c126
  have unit230 : (z 230 = true) := by
    simpa [unit174, unit231, unit232] using c136
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : (z 259 = true) := by
    simpa [unit201, unit258, unit257] using c1487
  have unit287 : (z 287 = true) := by
    simpa [unit288, unit345, unit289] using c147
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit317 : (z 317 = true) := by
    simpa [neg0, unit315, unit259] using c1543
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit259] using c1531
  have unit342 : ¬ (z 342 = true) := by
    simpa [unit286, unit287] using c38
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, unit229] using c28
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit286, unit172, unit230] using c34
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg4, unit260, unit316] using c1596
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c1576
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit203] using c1625
  have unit341 : (z 341 = true) := by
    simpa [unit342, unit286] using c2841
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit229] using c2834
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit318, unit317] using c1642
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit318] using c1691
  have unit262 : (z 262 = true) := by
    simpa [unit204, unit261, unit260] using c1637
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit319, unit205, unit261] using c1688
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit284, unit342, unit341] using c2795
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit204, unit205, unit262] using c1681
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit263, unit319, unit320] using c1744
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c1734
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg0, unit283, unit341] using c2746
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit282 : (z 282 = true) := by
    simpa [unit340, unit284, unit226] using c2735
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit206, unit205] using c1726
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit321, unit320] using c1792
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit263] using c1783
  have unit338 : (z 338 = true) := by
    simpa [unit339, unit340] using c2691
  have unit281 : (z 281 = true) := by
    simpa [unit225, unit282, unit283] using c2686
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit206] using c1775
  have unit323 : (z 323 = true) := by
    simpa [unit322, unit321] using c1841
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit337 : (z 337 = true) := by
    simpa [neg4, unit339, unit281] using c2643
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit207, unit208, unit265] using c1831
  have unit266 : (z 266 = true) := by
    simpa [unit322, unit264, unit208] using c1835
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg0, unit280, unit338] using c2596
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit267 : (z 267 = true) := by
    simpa [unit209, unit266, unit265] using c1887
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit209, unit208] using c1876
  have unit324 : (z 324 = true) := by
    simpa [neg4, unit322, unit266] using c1893
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit336, unit337] using c2542
  have unit278 : (z 278 = true) := by
    simpa [unit222, unit279, unit280] using c2536
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit268 : (z 268 = true) := by
    simpa [unit267, unit324, unit266] using c1940
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c1925
  have unit325 : (z 325 = true) := by
    simpa [unit324, unit345, unit323] using c1948
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit277 : (z 277 = true) := by
    simpa [unit221, unit278, unit279] using c2486
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg0, unit268, unit324] using c1996
  have unit269 : (z 269 = true) := by
    simpa [unit268, unit325, unit267] using c1990
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit210, unit211, unit268] using c1981
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit334, unit278] using c2439
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit333 : (z 333 = true) := by
    simpa [neg0, unit335, unit277] using c2443
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit326, unit325] using c2042
  have unit270 : (z 270 = true) := by
    simpa [unit212, unit269, unit268] using c2037
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c2026
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit328 : (z 328 = true) := by
    simpa [unit327, unit326] using c2091
  have unit271 : (z 271 = true) := by
    simpa [unit213, unit270, unit269] using c2087
  have unit331 : ¬ (z 331 = true) := by
    simpa [neg4, unit275, unit333] using c2346
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit329 : (z 329 = true) := by
    simpa [neg0, unit327, unit271] using c2143
  have unit272 : (z 272 = true) := by
    simpa [unit271, unit328, unit270] using c2140
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit331, unit217, unit275] using c2288
  simpa [unit273, unit272, unit329, unit271] using c2190

theorem derive57_3099 (z : ℕ → Bool)
    (c198 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 288 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg1, neg0, neg2] using c198
  simpa [unit288, neg0] using c3077

theorem derive57_3100 (z : ℕ → Bool)
    (c348 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 291 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3099 : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 292 = true) ∨ (z 293 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg1, neg0, neg2] using c348
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, neg0] using c292
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
  simpa [unit289, unit290, neg2] using c3099

theorem derive57_3101 (z : ℕ → Bool)
    (c498 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 294 = true))
    (c442 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c3100 : ¬ (z 292 = true) ∨ (z 293 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg1, neg0, neg2] using c498
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, neg0] using c442
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c391
  simpa [unit292, unit293, neg2] using c3100

theorem derive57_3102 (z : ℕ → Bool)
    (c648 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 297 = true))
    (c592 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg1, neg0, neg2] using c648
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, neg0] using c592
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c541
  simpa [unit295, unit296, neg2] using c3101

theorem derive57_3103 (z : ℕ → Bool)
    (c798 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 300 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3102 : ¬ (z 298 = true) ∨ (z 299 = true) ∨ ¬ (z 343 = true))
    : ¬ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg1, neg0, neg2] using c798
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg0] using c742
  have unit298 : (z 298 = true) := by
    simpa [unit299, unit300] using c691
  simpa [unit298, unit299, neg2] using c3102

theorem derive57_3104 (z : ℕ → Bool)
    (c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c90 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    : (z 290 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg0, neg1] using c242
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg3, neg0, neg2] using c293
  have unit288 : (z 288 = true) := by
    simpa [unit289, neg0] using c191
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286, unit288] using c90
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg4, unit286, unit288] using c94
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit230, unit231, unit288] using c139
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c184
  simpa [unit233, unit232, unit234] using c233

theorem derive57_3105 (z : ℕ → Bool)
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c192 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c290 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 233 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    (c93 : (z 230 = true) ∨ (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 286 = true))
    (c134 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c138 : (z 288 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c188 : (z 289 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    : (z 289 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ (z 296 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit286 : (z 286 = true) := by
    simpa [neg0] using c2857
  have unit233 : (z 233 = true) := by
    simpa [neg0, neg2, neg3] using c244
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, neg2] using c192
  have unit232 : (z 232 = true) := by
    simpa [unit233, neg2, neg1] using c239
  have unit235 : (z 235 = true) := by
    simpa [neg1, neg3, unit233] using c290
  have unit287 : (z 287 = true) := by
    simpa [unit288, neg0] using c141
  have unit230 : (z 230 = true) := by
    simpa [unit288, unit287, unit286] using c93
  have unit231 : (z 231 = true) := by
    simpa [unit230, unit232] using c134
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit288, unit230, unit232] using c138
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg0, unit231, unit233] using c188
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit174] using c175
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit175, unit176, unit233] using c231
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit177, unit176] using c276
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit236 : (z 236 = true) := by
    simpa [unit178, unit235, neg1] using c337
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg4, unit236] using c434
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg6, unit238, neg5] using c535
  simpa [unit181, unit180, unit182] using c475

theorem derive57_3106 (z : ℕ → Bool)
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c443 : (z 345 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 237 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c3104 : (z 290 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c295 : (z 234 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c3105 : (z 289 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ (z 296 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    : (z 293 = true) ∨ (z 295 = true) ∨ (z 240 = true) ∨ (z 296 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit294 : (z 294 = true) := by
    simpa [neg1, neg3] using c491
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg0, unit294] using c392
  have unit237 : ¬ (z 237 = true) := by
    simpa [neg4, neg0, neg1] using c443
  have unit291 : (z 291 = true) := by
    simpa [unit292, neg0] using c341
  have unit290 : (z 290 = true) := by
    simpa [unit291, unit292, neg4, neg5] using c3104
  have unit234 : (z 234 = true) := by
    simpa [unit292, unit291, unit290] using c295
  have unit289 : (z 289 = true) := by
    simpa [unit234, unit290, unit291, unit237, neg2, neg3] using c3105
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg5, unit289, unit291] using c246
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, unit234, unit291] using c289
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit237] using c383
  simpa [unit235, unit234, unit236] using c334

theorem derive57_3107 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c239 : (z 232 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 234 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c3101 : ¬ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 343 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c445 : (z 237 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c389 : (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 237 = true))
    (c338 : (z 292 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c275 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c584 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c737 : (z 186 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2785 : (z 341 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 227 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3103 : ¬ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 343 = true))
    (c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2586 : (z 223 = true) ∨ (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 281 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c993 : (z 344 = true) ∨ (z 304 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2536 : (z 222 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2439 : (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 278 = true))
    (c2447 : (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 335 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2338 : (z 332 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1398 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 312 = true))
    (c2089 : (z 269 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 271 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1440 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c2046 : (z 344 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c2039 : (z 268 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 270 = true))
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1487 : (z 201 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c2868 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1537 : (z 202 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1581 : (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 204 = true))
    (c1626 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1889 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 267 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    : (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 289 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg3] using c2858
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg4, neg5] using c342
  have unit290 : (z 290 = true) := by
    simpa [unit291, neg4] using c291
  have unit233 : (z 233 = true) := by
    simpa [unit291, unit290, neg3] using c245
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit290, neg2] using c239
  have unit231 : (z 231 = true) := by
    simpa [unit232, neg3, unit233] using c189
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg6, unit231, neg3] using c146
  have unit342 : (z 342 = true) := by
    simpa [unit286, unit287] using c37
  have unit288 : (z 288 = true) := by
    simpa [neg3] using c3077
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit343 : (z 343 = true) := by
    simpa [neg7, neg6] using c97
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg6, neg0, neg1] using c593
  have unit297 : (z 297 = true) := by
    simpa [neg0, neg1] using c591
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg0, unit343] using c3101
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit297] using c642
  have unit294 : (z 294 = true) := by
    simpa [unit295, neg0] using c491
  have unit237 : (z 237 = true) := by
    simpa [unit295, unit294, neg5] using c445
  have unit236 : (z 236 = true) := by
    simpa [neg4, neg5, unit294] using c394
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit294, unit236] using c440
  have unit235 : (z 235 = true) := by
    simpa [unit236, neg5, unit237] using c389
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg4, neg2, unit236] using c338
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit291, unit233, unit235] using c288
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit176 : (z 176 = true) := by
    simpa [unit177, unit178] using c275
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit233] using c232
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c176
  have unit239 : (z 239 = true) := by
    simpa [unit181, unit238, unit237] using c487
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit240, unit239] using c584
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit239] using c531
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit242 : (z 242 = true) := by
    simpa [unit241, unit240] using c633
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit229, unit230] using c30
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit285, unit286, unit342] using c2845
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit243 : (z 243 = true) := by
    simpa [unit299, unit241, unit185] using c685
  have unit244 : (z 244 = true) := by
    simpa [unit186, unit243, unit242] using c737
  have unit340 : ¬ (z 340 = true) := by
    simpa [neg7, unit284, unit342] using c2796
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit283 : (z 283 = true) := by
    simpa [unit341, unit285, unit227] using c2785
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit301 : (z 301 = true) := by
    simpa [neg6, unit299, unit243] using c743
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit282 : (z 282 = true) := by
    simpa [unit226, unit283, unit284] using c2736
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit245] using c831
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg7, unit245, unit301] using c846
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit343] using c3103
  have unit281 : (z 281 = true) := by
    simpa [unit225, unit282, unit283] using c2686
  have unit338 : (z 338 = true) := by
    simpa [neg6, unit340, unit282] using c2693
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit337 : ¬ (z 337 = true) := by
    simpa [neg7, unit281, unit339] using c2646
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit225, unit224, unit281] using c2632
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit247 : (z 247 = true) := by
    simpa [unit189, unit246, unit245] using c887
  have unit248 : (z 248 = true) := by
    simpa [unit190, unit247, unit246] using c937
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit279 : (z 279 = true) := by
    simpa [unit223, unit280, unit281] using c2586
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit306 : (z 306 = true) := by
    simpa [neg7, unit304, unit248] using c993
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit248] using c981
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit278 : (z 278 = true) := by
    simpa [unit222, unit279, unit280] using c2536
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit222, unit221, unit278] using c2482
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg6, unit249, unit305] using c1046
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit334 : (z 334 = true) := by
    simpa [neg7, unit336, unit278] using c2493
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : (z 251 = true) := by
    simpa [unit193, unit250, unit249] using c1087
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit334, unit278] using c2439
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit343, unit335] using c2447
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg6, unit276, unit334] using c2396
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit218, unit275] using c2332
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit194, unit250] using c1138
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit332, unit218, unit276] using c2338
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit217] using c2225
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit216, unit215, unit272] using c2182
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, unit331, unit330] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg7, unit272, unit330] using c2196
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit254] using c1281
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit271 : (z 271 = true) := by
    simpa [unit329, unit273, unit215] using c2185
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit256 : (z 256 = true) := by
    simpa [unit198, unit255, unit254] using c1337
  have unit313 : (z 313 = true) := by
    simpa [neg6, unit311, unit255] using c1343
  have unit270 : (z 270 = true) := by
    simpa [unit214, unit271, unit272] using c2136
  have unit257 : (z 257 = true) := by
    simpa [unit199, unit256, unit255] using c1387
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit314 : (z 314 = true) := by
    simpa [unit313, unit343, unit312] using c1398
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit327, unit271] using c2089
  have unit326 : (z 326 = true) := by
    simpa [neg6, unit328, unit270] using c2093
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg7, unit257, unit313] using c1446
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit314, unit256] using c1440
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit316 : ¬ (z 316 = true) := by
    simpa [neg6, unit258, unit314] using c1496
  have unit325 : ¬ (z 325 = true) := by
    simpa [neg7, unit269, unit327] using c2046
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit213, unit212, unit269] using c2032
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit326, unit270] using c2039
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit315] using c1541
  have unit259 : (z 259 = true) := by
    simpa [unit201, unit258, unit257] using c1487
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit267 : (z 267 = true) := by
    simpa [unit211, unit268, unit269] using c1986
  have unit266 : (z 266 = true) := by
    simpa [unit214, unit215, unit268, unit269] using c2868
  have unit260 : (z 260 = true) := by
    simpa [unit202, unit259, unit258] using c1537
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c1525
  have unit323 : (z 323 = true) := by
    simpa [unit324, unit325] using c1941
  have unit322 : (z 322 = true) := by
    simpa [neg7, unit324, unit266] using c1893
  have unit318 : (z 318 = true) := by
    simpa [neg7, unit316, unit260] using c1593
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit202, unit203, unit260] using c1581
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit203] using c1626
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit323, unit267] using c1889
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg6, unit261, unit317] using c1646
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit204] using c1675
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit319, unit318] using c1692
  simpa [unit320, unit206, unit262, unit264] using c1738

theorem derive57_3108 (z : ℕ → Bool)
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c37 : (z 286 = true) ∨ (z 342 = true) ∨ (z 287 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c436 : (z 180 = true) ∨ (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 238 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c287 : (z 177 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c380 : (z 236 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c580 : (z 240 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c694 : (z 242 = true) ∨ (z 298 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 300 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c791 : (z 301 = true) ∨ (z 300 = true) ∨ (z 302 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c843 : (z 344 = true) ∨ (z 301 = true) ∨ (z 303 = true) ∨ ¬ (z 245 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2677 : (z 282 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2628 : (z 167 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c2328 : (z 161 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2224 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 158 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2168 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c1443 : (z 344 = true) ∨ (z 313 = true) ∨ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2117 : (z 157 = true) ∨ (z 156 = true) ∨ (z 158 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1593 : (z 344 = true) ∨ (z 316 = true) ∨ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c1987 : (z 211 = true) ∨ (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 267 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1729 : (z 149 = true) ∨ (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 205 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1746 : (z 344 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1788 : (z 321 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    : ¬ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 299 = true) ∨ (z 240 = true) ∨ (z 236 = true) ∨ (z 298 = true) ∨ ¬ (z 230 = true) ∨ (z 287 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 286 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit238 : (z 238 = true) := by
    simpa [neg1, neg3] using c533
  have unit241 : (z 241 = true) := by
    simpa [neg3, neg1] using c583
  have unit342 : (z 342 = true) := by
    simpa [neg12, neg7] using c37
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg4, neg0] using c384
  have unit180 : (z 180 = true) := by
    simpa [neg4, neg0, unit238] using c436
  have unit181 : (z 181 = true) := by
    simpa [neg1, unit238, neg0] using c487
  have unit177 : (z 177 = true) := by
    simpa [unit235, neg10, neg11] using c287
  have unit179 : (z 179 = true) := by
    simpa [unit180, neg0, unit181] using c431
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit238, unit180] using c482
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit179] using c326
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, unit177, unit179] using c330
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg4, unit178, unit180] using c380
  have unit176 : (z 176 = true) := by
    simpa [unit177, neg10, unit178] using c281
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit121] using c367
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c317
  have unit175 : (z 175 = true) := by
    simpa [unit176, neg11, unit177] using c231
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit122, unit123, unit180] using c423
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit121, unit120, unit177] using c274
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg9, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, neg8, unit175] using c131
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit119, unit120] using c218
  have unit172 : (z 172 = true) := by
    simpa [unit173, neg6, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [neg7, unit173, neg8] using c86
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit183 : (z 183 = true) := by
    simpa [unit125, unit182, unit181] using c529
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg12, unit172, neg6] using c34
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg3, unit126, unit182] using c580
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit285, neg12, unit342] using c2845
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit184, neg3, unit241] using c636
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit340 : ¬ (z 340 = true) := by
    simpa [neg14, unit284, unit342] using c2796
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit186] using c723
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c684
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit242] using c733
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit242, neg5, neg2] using c694
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit228 : (z 228 = true) := by
    simpa [unit115, unit172, unit173] using c24
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit187 : (z 187 = true) := by
    simpa [unit243, unit185, unit129] using c727
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit300, neg2] using c742
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit285, unit171, unit172] using c2830
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : (z 245 = true) := by
    simpa [unit301, unit243, unit187] using c785
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit300] using c791
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit303 : (z 303 = true) := by
    simpa [neg14, unit301, unit245] using c843
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit189] using c873
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg13, unit246, unit302] using c896
  have unit224 : (z 224 = true) := by
    simpa [unit282, unit226, unit168] using c2677
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit191 : (z 191 = true) := by
    simpa [unit133, unit190, unit189] using c929
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit223 : (z 223 = true) := by
    simpa [unit167, unit224, unit225] using c2628
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit337 : ¬ (z 337 = true) := by
    simpa [neg14, unit281, unit339] using c2646
  have unit192 : (z 192 = true) := by
    simpa [unit134, unit191, unit190] using c979
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit279, unit337, unit336] using c2545
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit194, unit138] using c1177
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit217 : (z 217 = true) := by
    simpa [unit161, unit218, unit219] using c2328
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit329 : (z 329 = true) := by
    simpa [neg13, unit331, unit273] using c2243
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit255, unit141, unit197] using c1330
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit160, unit159, unit216] using c2224
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit158, unit159] using c2168
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg14, unit272, unit330] using c2196
  have unit315 : (z 315 = true) := by
    simpa [neg14, unit313, unit257] using c1443
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit201] using c1473
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit200, unit144] using c1477
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit158] using c2117
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c1518
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit318 : (z 318 = true) := by
    simpa [neg14, unit316, unit260] using c1593
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit145] using c1567
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit146, unit147, unit204] using c1623
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit319 : (z 319 = true) := by
    simpa [neg13, unit317, unit261] using c1643
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147] using c1668
  have unit206 : (z 206 = true) := by
    simpa [unit148, unit205, unit204] using c1679
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit211, unit269, unit268] using c1987
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit207 : (z 207 = true) := by
    simpa [unit149, unit206, unit205] using c1729
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg14, unit263, unit319] using c1746
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit321, unit207, unit263] using c1788
  simpa [unit266, unit265, unit267] using c1883

theorem derive57_3109 (z : ℕ → Bool)
    (c595 : (z 240 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c641 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c3108 : ¬ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 299 = true) ∨ (z 240 = true) ∨ (z 236 = true) ∨ (z 298 = true) ∨ ¬ (z 230 = true) ∨ (z 287 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 286 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    : (z 240 = true) ∨ (z 236 = true) ∨ (z 295 = true) ∨ ¬ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 230 = true) ∨ (z 287 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 286 = true) ∨ (z 291 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg0, neg4, neg3] using c595
  have unit299 : (z 299 = true) := by
    simpa [neg4, unit297] using c641
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg14, neg2, unit297] using c543
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit239, unit299, neg0, neg1, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg13, neg14] using c3108
  have unit235 : (z 235 = true) := by
    simpa [neg1, unit237] using c383
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg2, unit237, unit239] using c485
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg12, neg10, unit235] using c288
  have unit178 : (z 178 = true) := by
    simpa [neg1, unit235, neg9] using c337
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit235] using c331
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit181] using c425
  simpa [unit179, unit178, unit180] using c376

theorem derive57_3110 (z : ℕ → Bool)
    (c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c337 : (z 178 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c481 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 182 = true))
    (c126 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c575 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c84 : (z 173 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c631 : (z 183 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 185 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c638 : (z 298 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2834 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c781 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 188 = true))
    (c744 : (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c826 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c875 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c2735 : (z 340 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 226 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2646 : (z 344 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2625 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c931 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 191 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c948 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 303 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2582 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c987 : (z 191 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c1037 : (z 192 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c2432 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c2386 : (z 219 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1293 : (z 344 = true) ∨ (z 310 = true) ∨ (z 312 = true) ∨ ¬ (z 254 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2282 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2297 : (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 332 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c1337 : (z 198 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c2236 : (z 216 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1388 : (z 313 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2132 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 213 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c2084 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1531 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 203 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c2033 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c1576 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c1587 : (z 203 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1985 : (z 325 = true) ∨ (z 267 = true) ∨ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1982 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1637 : (z 204 = true) ∨ (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 260 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1939 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 268 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1698 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 318 = true))
    (c1896 : (z 344 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1740 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 262 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    : (z 237 = true) ∨ ¬ (z 240 = true) ∨ (z 236 = true) ∨ (z 295 = true) ∨ (z 298 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true) ∨ (z 291 = true) ∨ (z 286 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit343 : (z 343 = true) := by
    simpa [neg14, neg13] using c97
  have unit238 : (z 238 = true) := by
    simpa [neg0, neg2] using c433
  have unit235 : (z 235 = true) := by
    simpa [neg2, neg0] using c383
  have unit239 : (z 239 = true) := by
    simpa [unit238, neg1] using c534
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg11, neg10, unit235] using c288
  have unit178 : (z 178 = true) := by
    simpa [neg2, unit235, neg9] using c337
  have unit297 : (z 297 = true) := by
    simpa [neg14, neg3, unit239] using c543
  have unit241 : (z 241 = true) := by
    simpa [neg1, unit297, unit239] using c590
  have unit181 : (z 181 = true) := by
    simpa [neg0, unit238, unit239] using c486
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit235] using c331
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit177, unit178] using c276
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg4, unit297] using c642
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit177] using c225
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit176, unit175, neg8] using c182
  have unit300 : (z 300 = true) := by
    simpa [unit299, neg4] using c691
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit180, unit181, unit238] using c481
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit174, unit175] using c126
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c526
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit182] using c575
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit174] using c73
  have unit229 : (z 229 = true) := by
    simpa [unit173, neg6, neg7] using c84
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit183, unit184, unit241] using c631
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg4, unit184, neg1] using c638
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit173, unit172, unit229] using c28
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg12, unit172, neg6] using c34
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit242, unit241] using c684
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit242] using c733
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit229] using c2834
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit285, neg12, neg5] using c2845
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit186, unit187, unit244] using c781
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit243, unit299, unit300] using c744
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c2783
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, neg5] using c2792
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit188, unit187] using c826
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit188] using c875
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit245 : (z 245 = true) := by
    simpa [unit301, unit243, unit187] using c785
  have unit282 : (z 282 = true) := by
    simpa [unit340, unit284, unit226] using c2735
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit227, unit226, unit283] using c2732
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit339, unit283] using c2689
  have unit338 : (z 338 = true) := by
    simpa [neg13, unit340, unit282] using c2693
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit225, unit226] using c2676
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit304 : (z 304 = true) := by
    simpa [neg13, unit302, unit246] using c893
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit337 : ¬ (z 337 = true) := by
    simpa [neg14, unit281, unit339] using c2646
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit225] using c2625
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit189, unit190, unit247] using c931
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg14, unit248, unit304] using c996
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit343, unit303] using c948
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit224, unit223, unit280] using c2582
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c976
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit249 : (z 249 = true) := by
    simpa [unit191, unit248, unit247] using c987
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit250 : (z 250 = true) := by
    simpa [unit192, unit249, unit248] using c1037
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit192, unit193, unit250] using c1081
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, unit336, unit335] using c2495
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit221, unit220, unit277] using c2432
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, unit335] using c2442
  have unit332 : (z 332 = true) := by
    simpa [neg13, unit334, unit276] using c2393
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit275 : (z 275 = true) := by
    simpa [unit219, unit276, unit277] using c2386
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit195, unit196, unit253] using c1231
  have unit311 : (z 311 = true) := by
    simpa [unit310, unit309] using c1241
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit331 : (z 331 = true) := by
    simpa [neg14, unit333, unit275] using c2343
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : (z 312 = true) := by
    simpa [neg14, unit310, unit254] using c1293
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit218, unit217, unit274] using c2282
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit343, unit332] using c2297
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg13, unit273, unit331] using c2246
  have unit256 : (z 256 = true) := by
    simpa [unit198, unit255, unit254] using c1337
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg13, unit255, unit311] using c1346
  have unit272 : (z 272 = true) := by
    simpa [unit216, unit273, unit274] using c2236
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, unit256] using c1381
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit313, unit199, unit255] using c1388
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit271 : (z 271 = true) := by
    simpa [unit215, unit272, unit273] using c2186
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit216] using c2175
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, unit256] using c1434
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit328, unit214, unit272] using c2138
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit215, unit214, unit271] using c2132
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit257] using c1483
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit270, unit271] using c2084
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit201, unit202, unit259] using c1531
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit268 : (z 268 = true) := by
    simpa [unit269, unit270] using c2033
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, unit202] using c1576
  have unit261 : (z 261 = true) := by
    simpa [unit203, unit260, unit259] using c1587
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit316] using c1591
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit267 : (z 267 = true) := by
    simpa [unit325, unit269, unit211] using c1985
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit212, unit211, unit268] using c1982
  have unit262 : (z 262 = true) := by
    simpa [unit204, unit261, unit260] using c1637
  have unit319 : (z 319 = true) := by
    simpa [neg13, unit317, unit261] using c1643
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit324, unit268] using c1939
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit343, unit318] using c1698
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg14, unit266, unit324] using c1896
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit320, unit262] using c1740
  simpa [unit322, unit208, unit264, unit266] using c1838

theorem derive57_3113 (z : ℕ → Bool)
    (c1541 : (z 316 = true) ∨ (z 315 = true) ∨ (z 317 = true))
    (c1444 : (z 257 = true) ∨ (z 313 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 315 = true))
    (c1495 : (z 258 = true) ∨ (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 314 = true))
    (c1439 : (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 258 = true))
    (c2955 : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c2953 : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : (z 316 = true) ∨ (z 317 = true) ∨ ¬ (z 255 = true) ∨ (z 195 = true) ∨ (z 254 = true) ∨ ¬ (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit315 : (z 315 = true) := by
    simpa [neg0, neg1] using c1541
  have unit257 : (z 257 = true) := by
    simpa [neg6, neg5, unit315] using c1444
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit315, neg5] using c1495
  have unit256 : (z 256 = true) := by
    simpa [unit257, neg5, unit258] using c1439
  have unit196 : (z 196 = true) := by
    simpa [neg3, unit256, unit257, neg4, neg8, neg6, neg9, neg7, neg10, neg12, neg11] using c2955
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg2, unit256, unit257, neg4, neg6] using c2953
  have unit198 : (z 198 = true) := by
    simpa [neg4, neg2, unit256] using c1336
  simpa [unit197, unit196, unit198] using c1276

theorem derive57_3114 (z : ℕ → Bool)
    (c3113 : (z 316 = true) ∨ (z 317 = true) ∨ ¬ (z 255 = true) ∨ (z 195 = true) ∨ (z 254 = true) ∨ ¬ (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true))
    (c1548 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 315 = true))
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    : (z 317 = true) ∨ ¬ (z 255 = true) ∨ (z 195 = true) ∨ (z 254 = true) ∨ ¬ (z 314 = true) ∨ (z 313 = true) ∨ ¬ (z 249 = true) ∨ (z 251 = true) ∨ (z 189 = true) ∨ (z 248 = true) ∨ (z 245 = true) ∨ (z 186 = true) ∨ ¬ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit316 : (z 316 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c3113
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg0, unit316, neg12] using c1548
  simpa [unit315, neg4, unit316] using c1492

theorem derive57_3115 (z : ℕ → Bool)
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c2953 : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c2955 : (z 195 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 251 = true) ∨ (z 196 = true) ∨ (z 313 = true) ∨ (z 189 = true) ∨ ¬ (z 249 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 255 = true) ∨ (z 254 = true) ∨ (z 195 = true) ∨ ¬ (z 249 = true) ∨ (z 313 = true) ∨ (z 251 = true) ∨ (z 248 = true) ∨ (z 186 = true) ∨ (z 245 = true) ∨ (z 189 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit256 : (z 256 = true) := by
    simpa [neg1, neg0] using c1384
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg1, unit256, neg0, neg2, neg5] using c2953
  have unit198 : (z 198 = true) := by
    simpa [neg2, neg1, unit256] using c1336
  have unit196 : (z 196 = true) := by
    simpa [neg3, unit256, neg0, neg2, neg6, neg5, neg10, neg4, neg7, neg8, neg9] using c2955
  simpa [unit197, unit196, unit198] using c1276

theorem derive57_3116 (z : ℕ → Bool)
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    : ¬ (z 198 = true) ∨ (z 136 = true) ∨ ¬ (z 196 = true) ∨ (z 254 = true) ∨ (z 195 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit197 : (z 197 = true) := by
    simpa [neg2, neg0] using c1276
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg3, neg2, neg0] using c1280
  have unit139 : (z 139 = true) := by
    simpa [neg4, neg2, unit197] using c1228
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, neg2] using c1224
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  simpa [unit137, neg1, unit138] using c1117

theorem derive57_3117 (z : ℕ → Bool)
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    : (z 278 = true) ∨ (z 279 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit277 : (z 277 = true) := by
    simpa [neg0, neg1] using c2483
  have unit280 : (z 280 = true) := by
    simpa [neg1, neg0] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg4, neg3, unit277] using c2431
  have unit224 : (z 224 = true) := by
    simpa [neg6, neg5, unit280] using c2637
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, neg3] using c2476
  simpa [unit222, neg2, unit280, unit224] using c2581

theorem derive57_3118 (z : ℕ → Bool)
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c3117 : (z 278 = true) ∨ (z 279 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true))
    (c2438 : (z 334 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 223 = true) ∨ ¬ (z 220 = true) ∨ (z 219 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 336 = true) ∨ (z 337 = true) ∨ (z 282 = true) ∨ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg2, neg1] using c2376
  have unit217 : (z 217 = true) := by
    simpa [unit218, neg2] using c2325
  have unit279 : ¬ (z 279 = true) := by
    simpa [neg8, neg0, neg6] using c2588
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit279, neg8, neg7] using c2545
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, neg7] using c2492
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit278 : (z 278 = true) := by
    simpa [unit279, neg0, neg1, neg2, neg6, neg9] using c3117
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit334, neg1, unit278] using c2438
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg11, neg3, unit330] using c2196
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit328, neg5] using c2142
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg10, unit329, unit331] using c2243
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit273, neg3] using c2234
  have unit275 : (z 275 = true) := by
    simpa [unit274, unit273] using c2283
  have unit215 : (z 215 = true) := by
    simpa [unit273, neg3, neg4] using c2187
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, unit275] using c2384
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit217] using c2226
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit273, unit215, unit217] using c2230
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit335, unit277, unit279] using c2485
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit277, neg2, unit221] using c2427
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit217] using c2273
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit163] using c2367
  simpa [unit161, unit160, unit162] using c2318

theorem derive57_3119 (z : ℕ → Bool)
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    : (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 220 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit222 : (z 222 = true) := by
    simpa [neg0, neg1] using c2525
  simpa [neg0, neg2, unit222] using c2476

theorem derive57_3120 (z : ℕ → Bool)
    (c2797 : (z 340 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 342 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c2842 : (z 342 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    : ¬ (z 344 = true) ∨ ¬ (z 341 = true) ∨ (z 340 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit342 : ¬ (z 342 = true) := by
    simpa [neg2, neg1, neg0] using c2797
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit342, neg0] using c2861
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit342, neg1] using c2842
  simpa [unit286, unit289] using c2857

theorem derive57_3121 (z : ℕ → Bool)
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2643 : (z 344 = true) ∨ (z 337 = true) ∨ (z 339 = true) ∨ ¬ (z 281 = true))
    (c3120 : ¬ (z 344 = true) ∨ ¬ (z 341 = true) ∨ (z 340 = true))
    : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg5, neg0, neg2] using c2545
  have unit338 : (z 338 = true) := by
    simpa [neg0, unit336] using c2591
  have unit339 : ¬ (z 339 = true) := by
    simpa [neg3, neg1, unit338] using c2695
  have unit341 : (z 341 = true) := by
    simpa [neg1, unit339] using c2741
  have unit344 : (z 344 = true) := by
    simpa [neg0, unit339, neg4] using c2643
  simpa [unit344, unit341, neg1] using c3120

theorem derive57_3126 (z : ℕ → Bool)
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c90 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c141 : (z 288 = true) ∨ (z 287 = true) ∨ (z 289 = true))
    : (z 287 = true) ∨ ¬ (z 286 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c2858
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, neg1] using c90
  simpa [unit288, neg0, unit289] using c141

theorem derive57_3129 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c2848 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 341 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2840 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 284 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c2794 : (z 284 = true) ∨ (z 340 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 342 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c184 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2744 : (z 283 = true) ∨ (z 339 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 341 = true))
    (c245 : (z 233 = true) ∨ (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 289 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c2690 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c296 : (z 345 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c2543 : (z 345 = true) ∨ (z 335 = true) ∨ (z 337 = true) ∨ ¬ (z 279 = true))
    (c2540 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 278 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c2494 : (z 278 = true) ∨ (z 334 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 336 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c443 : (z 345 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 237 = true))
    (c2444 : (z 277 = true) ∨ (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 335 = true))
    (c2390 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c495 : (z 238 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c545 : (z 239 = true) ∨ (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 295 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c2240 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 272 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2194 : (z 272 = true) ∨ (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 330 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2144 : (z 271 = true) ∨ (z 327 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 329 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c795 : (z 244 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2090 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 269 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c845 : (z 245 = true) ∨ (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 301 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c889 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 247 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1894 : (z 266 = true) ∨ (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 324 = true))
    (c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true))
    (c1844 : (z 265 = true) ∨ (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 323 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1683 : (z 262 = true) ∨ (z 261 = true) ∨ (z 263 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1145 : (z 251 = true) ∨ (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 307 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1196 : (z 345 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1594 : (z 260 = true) ∨ (z 316 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 318 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    : (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit288 : (z 288 = true) := by
    simpa [neg2] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg2] using c2858
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, neg1] using c38
  have unit231 : (z 231 = true) := by
    simpa [unit287, unit288, neg2] using c144
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit286, neg1, neg3] using c2848
  have unit285 : (z 285 = true) := by
    simpa [unit286, neg1, neg3] using c2845
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg0, unit285] using c30
  have unit284 : ¬ (z 284 = true) := by
    simpa [neg0, unit285, neg1] using c2840
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit230, unit231, unit288] using c139
  have unit340 : (z 340 = true) := by
    simpa [unit284, neg3, neg1] using c2794
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit232, unit231] using c184
  have unit290 : (z 290 = true) := by
    simpa [unit232, neg2, unit288] using c195
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit339 : (z 339 = true) := by
    simpa [unit283, unit340, neg3] using c2744
  have unit291 : (z 291 = true) := by
    simpa [unit233, unit290, neg2] using c245
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c233
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit283, unit282, unit339] using c2690
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit345, unit234, unit290] using c296
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, unit234, unit291] using c289
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, unit291] using c342
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit335 : (z 335 = true) := by
    simpa [unit345, unit337, unit279] using c2543
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit280, unit279, unit336] using c2540
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit334 : (z 334 = true) := by
    simpa [unit278, unit335, unit336] using c2494
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit236, unit237, unit294] using c439
  have unit295 : (z 295 = true) := by
    simpa [unit345, unit293, unit237] using c443
  have unit333 : (z 333 = true) := by
    simpa [unit277, unit334, unit335] using c2444
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit277, unit276, unit333] using c2390
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit345, unit276, unit334] using c2396
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit237] using c484
  have unit296 : (z 296 = true) := by
    simpa [unit238, unit295, unit294] using c495
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit297 : (z 297 = true) := by
    simpa [unit239, unit296, unit295] using c545
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit345, unit240, unit296] using c596
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit239, unit240, unit297] using c589
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit274, unit273, unit330] using c2240
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit328 : (z 328 = true) := by
    simpa [unit272, unit329, unit330] using c2194
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit243, unit300] using c739
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit327 : (z 327 = true) := by
    simpa [unit271, unit328, unit329] using c2144
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit302 : (z 302 = true) := by
    simpa [unit244, unit301, unit300] using c795
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit271, unit270, unit327] using c2090
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit303 : (z 303 = true) := by
    simpa [unit245, unit302, unit301] using c845
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit345, unit246, unit302] using c896
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit245, unit246, unit303] using c889
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit268, unit267, unit324] using c1940
  have unit323 : (z 323 = true) := by
    simpa [unit345, unit325, unit267] using c1943
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit307 : (z 307 = true) := by
    simpa [unit345, unit305, unit249] using c1043
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c1833
  have unit322 : (z 322 = true) := by
    simpa [unit266, unit323, unit324] using c1894
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit248, unit249, unit306] using c1039
  have unit321 : (z 321 = true) := by
    simpa [unit265, unit322, unit323] using c1844
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit265, unit264, unit321] using c1790
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit345, unit264, unit322] using c1796
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : (z 308 = true) := by
    simpa [unit250, unit307, unit306] using c1095
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit263, unit264] using c1734
  have unit261 : (z 261 = true) := by
    simpa [unit262, unit263] using c1683
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit320, unit321] using c1742
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit320] using c1691
  have unit309 : (z 309 = true) := by
    simpa [unit251, unit308, unit307] using c1145
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit251, unit252, unit309] using c1189
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit345, unit252, unit308] using c1196
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit262, unit261, unit318] using c1640
  have unit317 : (z 317 = true) := by
    simpa [unit345, unit319, unit261] using c1643
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit260, unit261] using c1584
  have unit316 : (z 316 = true) := by
    simpa [unit260, unit317, unit318] using c1594
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit260] using c1533
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit254, unit255, unit312] using c1339
  have unit313 : (z 313 = true) := by
    simpa [unit345, unit311, unit255] using c1343
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit345, unit258, unit316] using c1496
  simpa [unit256, unit314, unit313, unit312] using c1395

theorem derive57_3130 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c3129 : (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c2789 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 285 = true))
    (c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2848 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 341 = true))
    (c2796 : (z 344 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2653 : (z 338 = true) ∨ (z 345 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 343 = true))
    (c2746 : (z 343 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c242 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2486 : (z 221 = true) ∨ (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 279 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c2439 : (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 278 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c548 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 295 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c2286 : (z 217 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c2197 : (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c796 : (z 343 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1090 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1093 : (z 343 = true) ∨ (z 306 = true) ∨ (z 308 = true) ∨ ¬ (z 250 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1148 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 307 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1196 : (z 345 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1782 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1736 : (z 206 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1639 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 262 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 340 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit288 : (z 288 = true) := by
    simpa [neg2] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg2] using c2858
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, neg1] using c38
  have unit231 : (z 231 = true) := by
    simpa [unit287, unit288, neg2] using c144
  have unit229 : (z 229 = true) := by
    simpa [neg1, neg2, neg3] using c3129
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit287, unit229, unit231] using c86
  have unit285 : (z 285 = true) := by
    simpa [unit286, neg1, neg3] using c2845
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit231] using c82
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit286, unit285, unit230] using c34
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c73
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit173, unit174, unit231] using c131
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c176
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit288, unit230] using c140
  have unit233 : (z 233 = true) := by
    simpa [unit232, neg2, unit231] using c190
  have unit234 : (z 234 = true) := by
    simpa [unit176, unit233, unit232] using c237
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c225
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit234] using c281
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit284 : (z 284 = true) := by
    simpa [unit285, neg1, unit229] using c2839
  have unit283 : (z 283 = true) := by
    simpa [unit284, neg3, unit285] using c2789
  have unit282 : (z 282 = true) := by
    simpa [unit226, unit283, unit284] using c2736
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit286, neg1, neg3] using c2848
  have unit344 : (z 344 = true) := by
    simpa [unit284, neg0, neg1] using c2796
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, neg0] using c2696
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit338, unit345, unit344] using c2653
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit343, unit283, neg3] using c2746
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit343, unit232, unit288] using c196
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit339, unit225, unit283] using c2688
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit290, neg2] using c242
  have unit292 : (z 292 = true) := by
    simpa [unit345, unit290, unit234] using c293
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit291, unit177, unit233] using c288
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, unit338, unit337] using c2595
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit277 : (z 277 = true) := by
    simpa [unit221, unit278, unit279] using c2486
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit237] using c431
  have unit238 : (z 238 = true) := by
    simpa [unit294, unit236, unit180] using c435
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit295, unit237] using c490
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit334, unit278] using c2439
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit333 : (z 333 = true) := by
    simpa [unit343, unit335, unit277] using c2443
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit296 : (z 296 = true) := by
    simpa [unit343, unit294, unit238] using c493
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit296, unit238] using c540
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit345, unit276, unit334] using c2396
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit344, unit295] using c548
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit345, unit240, unit296] using c596
  have unit274 : (z 274 = true) := by
    simpa [unit218, unit275, unit276] using c2336
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, unit240] using c581
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit297, unit239] using c590
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit273 : (z 273 = true) := by
    simpa [unit217, unit274, unit275] using c2286
  have unit330 : (z 330 = true) := by
    simpa [unit343, unit332, unit274] using c2293
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit242 : (z 242 = true) := by
    simpa [unit184, unit241, unit240] using c637
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit273] using c2232
  have unit243 : (z 243 = true) := by
    simpa [unit185, unit242, unit241] using c687
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit344, unit330] using c2197
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit343, unit271, unit329] using c2146
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit343, unit244, unit300] using c796
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit345, unit270, unit328] using c2096
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit270] using c2082
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit345, unit302, unit246] using c893
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit250 : (z 250 = true) := by
    simpa [unit306, unit248, unit192] using c1035
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit267] using c1932
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit345, unit267, unit325] using c1946
  have unit307 : (z 307 = true) := by
    simpa [unit345, unit305, unit249] using c1043
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit307, unit249] using c1090
  have unit308 : (z 308 = true) := by
    simpa [unit343, unit306, unit250] using c1093
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit265 : (z 265 = true) := by
    simpa [unit209, unit266, unit267] using c1886
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit249, unit308] using c2927
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit344, unit307] using c1148
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit321 : (z 321 = true) := by
    simpa [unit343, unit323, unit265] using c1843
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit345, unit264, unit322] using c1796
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit345, unit252, unit308] using c1196
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit321, unit265] using c1789
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit264] using c1782
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit320, unit321] using c1742
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit320] using c1691
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit343, unit253, unit309] using c1246
  have unit254 : (z 254 = true) := by
    simpa [unit196, unit253, unit252] using c1237
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit262 : (z 262 = true) := by
    simpa [unit206, unit263, unit264] using c1736
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c1726
  have unit255 : (z 255 = true) := by
    simpa [unit197, unit254, unit253] using c1287
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit261 : (z 261 = true) := by
    simpa [unit205, unit262, unit263] using c1686
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit254] using c1340
  have unit313 : (z 313 = true) := by
    simpa [unit345, unit311, unit255] using c1343
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit205, unit204, unit261] using c1632
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit318, unit262] using c1639
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit343, unit256, unit312] using c1396
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit259 : (z 259 = true) := by
    simpa [unit203, unit260, unit261] using c1586
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  simpa [unit315, unit201, unit257, unit259] using c1488

theorem derive57_3131 (z : ℕ → Bool)
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2845 : (z 285 = true) ∨ (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 341 = true))
    (c38 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 287 = true))
    (c2848 : (z 286 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 341 = true))
    (c144 : (z 231 = true) ∨ (z 287 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 289 = true))
    (c3129 : (z 229 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2839 : (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 229 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2789 : (z 283 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 285 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c21 : (z 172 = true) ∨ (z 228 = true) ∨ (z 173 = true))
    (c73 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c225 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c2682 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 224 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c3130 : ¬ (z 340 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2742 : (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 341 = true))
    (c3120 : ¬ (z 344 = true) ∨ ¬ (z 341 = true) ∨ (z 340 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c2688 : (z 339 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c97 : (z 344 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2645 : (z 281 = true) ∨ (z 339 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 337 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c3099 : ¬ (z 289 = true) ∨ (z 290 = true) ∨ ¬ (z 343 = true))
    (c292 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c341 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c2592 : (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c2541 : (z 336 = true) ∨ (z 335 = true) ∨ (z 337 = true))
    (c2535 : (z 336 = true) ∨ (z 278 = true) ∨ (z 280 = true) ∨ ¬ (z 222 = true))
    (c2532 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 221 = true))
    (c383 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c394 : (z 236 = true) ∨ (z 292 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 294 = true))
    (c2489 : (z 277 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 279 = true))
    (c2493 : (z 344 = true) ∨ (z 334 = true) ∨ (z 336 = true) ∨ ¬ (z 278 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c431 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 181 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c2436 : (z 220 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c2447 : (z 333 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 335 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c491 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c487 : (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2346 : (z 344 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2382 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 218 = true))
    (c543 : (z 344 = true) ∨ (z 295 = true) ∨ (z 297 = true) ∨ ¬ (z 239 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2291 : (z 331 = true) ∨ (z 330 = true) ∨ (z 332 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c581 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 184 = true))
    (c2286 : (z 217 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2196 : (z 344 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c693 : (z 344 = true) ∨ (z 298 = true) ∨ (z 300 = true) ∨ ¬ (z 242 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c731 : (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 187 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c740 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 242 = true))
    (c743 : (z 345 = true) ∨ (z 299 = true) ∨ (z 301 = true) ∨ ¬ (z 243 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c2091 : (z 327 = true) ∨ (z 326 = true) ∨ (z 328 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2136 : (z 214 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c787 : (z 187 = true) ∨ (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 243 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3103 : ¬ (z 301 = true) ∨ (z 302 = true) ∨ ¬ (z 343 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c881 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 190 = true))
    (c2082 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2045 : (z 269 = true) ∨ (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 325 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1992 : (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 326 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1035 : (z 306 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true))
    (c1031 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 193 = true))
    (c1932 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1087 : (z 193 = true) ∨ (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 249 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1893 : (z 344 = true) ∨ (z 322 = true) ∨ (z 324 = true) ∨ ¬ (z 266 = true))
    (c2927 : ¬ (z 251 = true) ∨ (z 252 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 308 = true))
    (c1143 : (z 344 = true) ∨ (z 307 = true) ∨ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1181 : (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 196 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1847 : (z 321 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 323 = true))
    (c1796 : (z 345 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1196 : (z 345 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1789 : (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 265 = true))
    (c1782 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 206 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1237 : (z 196 = true) ∨ (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 252 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1736 : (z 206 = true) ∨ (z 262 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 264 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1675 : (z 205 = true) ∨ (z 204 = true) ∨ (z 206 = true))
    (c1686 : (z 205 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1331 : (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 199 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1639 : (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 262 = true))
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1586 : (z 203 = true) ∨ (z 259 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 261 = true))
    (c1446 : (z 344 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1488 : (z 315 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit288 : (z 288 = true) := by
    simpa [neg1] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg1] using c2858
  have unit285 : (z 285 = true) := by
    simpa [unit286, neg0, neg2] using c2845
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, neg0] using c38
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit286, neg0, neg2] using c2848
  have unit231 : (z 231 = true) := by
    simpa [unit287, unit288, neg1] using c144
  have unit229 : (z 229 = true) := by
    simpa [neg0, neg1, neg2] using c3129
  have unit284 : (z 284 = true) := by
    simpa [unit285, neg0, unit229] using c2839
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit287, unit229, unit231] using c86
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit231] using c82
  have unit283 : (z 283 = true) := by
    simpa [unit284, neg2, unit285] using c2789
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit286, unit285, unit230] using c34
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit288, unit230] using c140
  have unit228 : (z 228 = true) := by
    simpa [unit172, unit173] using c21
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c73
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit233 : (z 233 = true) := by
    simpa [unit232, neg1, unit231] using c190
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit173, unit174, unit231] using c131
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c176
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit282 : (z 282 = true) := by
    simpa [unit226, unit283, unit284] using c2736
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c225
  have unit234 : (z 234 = true) := by
    simpa [unit176, unit233, unit232] using c237
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit226, unit225, unit282] using c2682
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit234] using c281
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, unit225] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit340 : ¬ (z 340 = true) := by
    simpa [neg0, neg1, neg2] using c3130
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit340, neg2] using c2742
  have unit344 : ¬ (z 344 = true) := by
    simpa [neg2, unit340] using c3120
  have unit338 : (z 338 = true) := by
    simpa [unit345, unit340, unit282] using c2693
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit339, unit225, unit283] using c2688
  have unit343 : (z 343 = true) := by
    simpa [unit344, unit345] using c97
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit344, unit233, neg1] using c246
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit281, unit339, unit338] using c2645
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit290 : (z 290 = true) := by
    simpa [neg1, unit343] using c3099
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit291, unit290] using c292
  have unit293 : (z 293 = true) := by
    simpa [unit292, unit291] using c341
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit291, unit177, unit233] using c288
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit337, unit338] using c2592
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit335 : (z 335 = true) := by
    simpa [unit336, unit337] using c2541
  have unit278 : (z 278 = true) := by
    simpa [unit336, unit280, unit222] using c2535
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit223, unit222, unit279] using c2532
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit235] using c383
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit236, unit292, unit293] using c394
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit335, unit279] using c2489
  have unit334 : (z 334 = true) := by
    simpa [unit344, unit336, unit278] using c2493
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit179, unit180, unit237] using c431
  have unit238 : (z 238 = true) := by
    simpa [unit294, unit236, unit180] using c435
  have unit276 : (z 276 = true) := by
    simpa [unit220, unit277, unit278] using c2436
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit343, unit335] using c2447
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit296 : (z 296 = true) := by
    simpa [unit295, unit294] using c491
  have unit239 : (z 239 = true) := by
    simpa [unit181, unit238, unit237] using c487
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit181, unit180] using c476
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit345, unit276, unit334] using c2396
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit344, unit275, unit333] using c2346
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit220, unit219, unit276] using c2382
  have unit297 : (z 297 = true) := by
    simpa [unit344, unit295, unit239] using c543
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit296, unit238] using c540
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit274 : (z 274 = true) := by
    simpa [unit218, unit275, unit276] using c2336
  have unit330 : (z 330 = true) := by
    simpa [unit331, unit332] using c2291
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit241 : (z 241 = true) := by
    simpa [unit240, unit297, unit239] using c590
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit345, unit240, unit296] using c596
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit182, unit183, unit240] using c581
  have unit273 : (z 273 = true) := by
    simpa [unit217, unit274, unit275] using c2286
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit242 : (z 242 = true) := by
    simpa [unit184, unit241, unit240] using c637
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit329 : (z 329 = true) := by
    simpa [unit345, unit331, unit273] using c2243
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit344, unit272, unit330] using c2196
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit217, unit216, unit273] using c2232
  have unit300 : (z 300 = true) := by
    simpa [unit344, unit298, unit242] using c693
  have unit243 : (z 243 = true) := by
    simpa [unit185, unit242, unit241] using c687
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit185, unit186, unit243] using c731
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit328, unit329] using c2142
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit244 : (z 244 = true) := by
    simpa [unit243, unit300, unit242] using c740
  have unit301 : (z 301 = true) := by
    simpa [unit345, unit299, unit243] using c743
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit326 : (z 326 = true) := by
    simpa [unit327, unit328] using c2091
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit270 : (z 270 = true) := by
    simpa [unit214, unit271, unit272] using c2136
  have unit245 : (z 245 = true) := by
    simpa [unit187, unit244, unit243] using c787
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit344, unit245, unit301] using c846
  have unit302 : (z 302 = true) := by
    simpa [unit301, unit343] using c3103
  have unit246 : (z 246 = true) := by
    simpa [unit188, unit245, unit244] using c837
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit246] using c881
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit214, unit213, unit270] using c2082
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, unit245] using c888
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit269, unit327, unit326] using c2045
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit325, unit326] using c1992
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit345, unit249, unit305] using c1046
  have unit250 : (z 250 = true) := by
    simpa [unit306, unit248, unit192] using c1035
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit191, unit192, unit249] using c1031
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit211, unit210, unit267] using c1932
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  have unit323 : (z 323 = true) := by
    simpa [unit345, unit325, unit267] using c1943
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit251 : (z 251 = true) := by
    simpa [unit193, unit250, unit249] using c1087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit265 : (z 265 = true) := by
    simpa [unit209, unit266, unit267] using c1886
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit322 : (z 322 = true) := by
    simpa [unit344, unit324, unit266] using c1893
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit249, unit308] using c2927
  have unit309 : (z 309 = true) := by
    simpa [unit344, unit307, unit251] using c1143
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit194, unit195, unit252] using c1181
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit343, unit323] using c1847
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit345, unit264, unit322] using c1796
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit309, unit251] using c1190
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit345, unit252, unit308] using c1196
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit321, unit265] using c1789
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit208, unit207, unit264] using c1782
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit320, unit321] using c1742
  have unit318 : (z 318 = true) := by
    simpa [unit319, unit320] using c1691
  have unit254 : (z 254 = true) := by
    simpa [unit196, unit253, unit252] using c1237
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit262 : (z 262 = true) := by
    simpa [unit206, unit263, unit264] using c1736
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c1726
  have unit255 : (z 255 = true) := by
    simpa [unit197, unit254, unit253] using c1287
  have unit204 : (z 204 = true) := by
    simpa [unit205, unit206] using c1675
  have unit261 : (z 261 = true) := by
    simpa [unit205, unit262, unit263] using c1686
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit254] using c1340
  have unit313 : (z 313 = true) := by
    simpa [unit345, unit311, unit255] using c1343
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit197, unit198, unit255] using c1331
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit205, unit204, unit261] using c1632
  have unit260 : (z 260 = true) := by
    simpa [unit261, unit318, unit262] using c1639
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit313, unit255] using c1390
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit259 : (z 259 = true) := by
    simpa [unit203, unit260, unit261] using c1586
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit344, unit257, unit313] using c1446
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  simpa [unit315, unit201, unit257, unit259] using c1488

theorem derive57_3132 (z : ℕ → Bool)
    (c2953 : ¬ (z 255 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true) ∨ (z 254 = true) ∨ (z 313 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 197 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true) ∨ (z 254 = true) ∨ ¬ (z 257 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2, neg0, neg4, neg3, neg1] using c2953
  simpa [unit256, neg2, neg4] using c1384

theorem derive57_3133 (z : ℕ → Bool)
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c92 : (z 230 = true) ∨ (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 288 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2737 : (z 226 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c2686 : (z 225 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c32 : (z 172 = true) ∨ (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c2732 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2681 : (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 226 = true))
    (c88 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 229 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c146 : (z 345 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c190 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 231 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c196 : (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 290 = true))
    (c246 : (z 344 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c2628 : (z 167 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c2442 : (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c2385 : (z 333 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 219 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2343 : (z 344 = true) ∨ (z 331 = true) ∨ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c529 : (z 125 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c2242 : (z 330 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c546 : (z 344 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c2092 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1931 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 211 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c2992 : (z 269 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1824 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 150 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c996 : (z 344 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1091 : (z 307 = true) ∨ (z 306 = true) ∨ (z 308 = true))
    (c1032 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 191 = true))
    (c1038 : (z 306 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1677 : (z 262 = true) ∨ (z 204 = true) ∨ (z 206 = true) ∨ ¬ (z 148 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1628 : (z 147 = true) ∨ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 205 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1144 : (z 251 = true) ∨ (z 307 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 309 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c2929 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ (z 306 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 305 = true))
    (c1238 : (z 310 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    (c3132 : ¬ (z 197 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true) ∨ (z 254 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 284 = true) ∨ ¬ (z 287 = true) ∨ (z 344 = true) ∨ ¬ (z 289 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg4, neg1] using c2634
  have unit279 : (z 279 = true) := by
    simpa [unit280, neg4] using c2583
  have unit288 : (z 288 = true) := by
    simpa [neg8] using c3077
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg8] using c2858
  have unit230 : (z 230 = true) := by
    simpa [unit286, neg6, unit288] using c92
  have unit285 : ¬ (z 285 = true) := by
    simpa [neg5, neg0] using c2784
  have unit226 : (z 226 = true) := by
    simpa [neg5, neg0, neg1] using c2737
  have unit225 : (z 225 = true) := by
    simpa [neg4, neg1, neg0] using c2686
  have unit229 : (z 229 = true) := by
    simpa [unit285, neg5] using c2833
  have unit172 : (z 172 = true) := by
    simpa [unit285, unit229, unit230] using c32
  have unit227 : (z 227 = true) := by
    simpa [unit226, neg0, unit225] using c2732
  have unit224 : (z 224 = true) := by
    simpa [unit225, neg1, unit226] using c2681
  have unit231 : (z 231 = true) := by
    simpa [unit230, neg6, unit229] using c88
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit172] using c2826
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit285, unit227, unit172] using c2830
  have unit345 : (z 345 = true) := by
    simpa [unit231, neg6, neg8] using c146
  have unit232 : (z 232 = true) := by
    simpa [unit231, unit288, unit230] using c140
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit229, unit228] using c28
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg5, unit226, unit228] using c2780
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg7, unit345] using c98
  have unit233 : (z 233 = true) := by
    simpa [unit232, neg8, unit231] using c190
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit230, unit172] using c80
  have unit115 : (z 115 = true) := by
    simpa [unit171, unit170] using c2817
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit343, unit232, unit288] using c196
  have unit291 : ¬ (z 291 = true) := by
    simpa [neg7, unit233, neg8] using c246
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit231, unit173] using c132
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit171, unit115, unit172] using c19
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit176 : (z 176 = true) := by
    simpa [unit175, unit232, unit174] using c182
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c66
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit233, unit175] using c232
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit290, unit176, unit232] using c238
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c117
  have unit223 : (z 223 = true) := by
    simpa [unit167, unit224, unit225] using c2628
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit280, unit166, unit224] using c2580
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit291, unit177, unit233] using c288
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit117, unit118, unit175] using c173
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c333
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit119, unit118] using c218
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, neg3, neg2] using c2495
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit220] using c2424
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg7, unit236, unit292] using c396
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit119] using c267
  have unit178 : (z 178 = true) := by
    simpa [unit120, unit177, unit176] using c279
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit334, neg2] using c2442
  have unit219 : (z 219 = true) := by
    simpa [unit277, unit221, unit163] using c2427
  have unit218 : (z 218 = true) := by
    simpa [unit162, unit219, unit220] using c2378
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit235, unit121, unit177] using c330
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit178] using c323
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit275 : (z 275 = true) := by
    simpa [unit333, unit277, unit219] using c2385
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit160, unit217] using c2274
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c376
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit179, unit235, unit236] using c386
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit331 : (z 331 = true) := by
    simpa [neg7, unit333, unit275] using c2343
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit215 : (z 215 = true) := by
    simpa [unit159, unit216, unit217] using c2228
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c425
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit237, unit236] using c434
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit122] using c417
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit181] using c473
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit343, unit274, unit332] using c2296
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, unit214] using c2124
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit182 : (z 182 = true) := by
    simpa [unit238, unit180, unit124] using c477
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit183 : (z 183 = true) := by
    simpa [unit125, unit182, unit181] using c529
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit330, unit331] using c2242
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit297 : ¬ (z 297 = true) := by
    simpa [neg7, unit239, unit295] using c546
  have unit240 : (z 240 = true) := by
    simpa [unit296, unit238, unit182] using c535
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit297, unit183, unit239] using c588
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit240, unit182] using c582
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit271, unit157, unit215] using c2130
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit241, unit127, unit183] using c630
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit184] using c623
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit213, unit271, unit270] using c2087
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit327, unit328] using c2092
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit210 : (z 210 = true) := by
    simpa [unit268, unit212, unit154] using c1977
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit155, unit154, unit211] using c1974
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit187] using c773
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit188 : (z 188 = true) := by
    simpa [unit244, unit186, unit130] using c777
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit267, unit211] using c1931
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit154] using c1918
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit269, unit323, unit268, unit271, unit327] using c2992
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit266, unit210] using c1881
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c1867
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit265, unit323, unit322] using c1845
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit208] using c1824
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit265, unit151, unit209] using c1830
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit305 : (z 305 = true) := by
    simpa [unit343, unit303, unit247] using c943
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit190] using c923
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit321, unit322] using c1792
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c1768
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c1776
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit207] using c1725
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg7, unit248, unit304] using c996
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit319 : (z 319 = true) := by
    simpa [unit320, unit321] using c1741
  have unit148 : (z 148 = true) := by
    simpa [unit149, unit150] using c1717
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit205] using c1674
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit206, unit264, unit263] using c1737
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit306, unit305] using c1042
  have unit308 : (z 308 = true) := by
    simpa [unit307, unit306] using c1091
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit249, unit191] using c1032
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit306, unit192, unit248] using c1038
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit204 : (z 204 = true) := by
    simpa [unit262, unit206, unit148] using c1677
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit262, unit263] using c1684
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit193] using c1073
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit260 : (z 260 = true) := by
    simpa [unit318, unit262, unit204] using c1635
  have unit203 : (z 203 = true) := by
    simpa [unit147, unit204, unit205] using c1628
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit251, unit307, unit308] using c1144
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit259 : (z 259 = true) := by
    simpa [unit317, unit261, unit203] using c1585
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit309, unit308] using c1192
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit251, unit252, unit306, unit196, unit305] using c2929
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, unit196, unit252] using c1238
  have unit315 : (z 315 = true) := by
    simpa [unit343, unit317, unit259] using c1543
  have unit258 : (z 258 = true) := by
    simpa [unit259, unit316, unit260] using c1539
  have unit197 : (z 197 = true) := by
    simpa [unit253, unit195, unit139] using c1227
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit257 : (z 257 = true) := by
    simpa [unit258, unit315, unit259] using c1489
  simpa [unit197, unit313, unit255, unit254, unit257] using c3132

theorem derive57_3134 (z : ℕ → Bool)
    (c2685 : (z 339 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 225 = true))
    (c2783 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c30 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c34 : (z 286 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 230 = true))
    (c2836 : (z 228 = true) ∨ (z 284 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 229 = true))
    (c2832 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    : (z 283 = true) ∨ (z 281 = true) ∨ (z 284 = true) ∨ (z 339 = true) ∨ ¬ (z 230 = true) ∨ (z 286 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg3, neg1, neg0] using c2685
  have unit285 : (z 285 = true) := by
    simpa [neg2, neg0] using c2783
  have unit229 : (z 229 = true) := by
    simpa [unit285, neg4] using c30
  have unit172 : ¬ (z 172 = true) := by
    simpa [neg5, unit285, neg4] using c34
  have unit228 : (z 228 = true) := by
    simpa [neg2, unit285, unit229] using c2836
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit172, unit228, unit285] using c2832
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  simpa [unit226, unit225, unit227] using c2725

theorem derive57_3135 (z : ℕ → Bool)
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c32 : (z 172 = true) ∨ (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2778 : (z 170 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c28 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c182 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 174 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c396 : (z 344 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c429 : (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c779 : (z 130 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c3083 : (z 344 = true) ∨ (z 304 = true) ∨ (z 248 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    : ¬ (z 227 = true) ∨ (z 291 = true) ∨ (z 290 = true) ∨ ¬ (z 233 = true) ∨ (z 343 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true) ∨ (z 226 = true) ∨ ¬ (z 229 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit292 : (z 292 = true) := by
    simpa [neg1, neg2] using c291
  have unit172 : (z 172 = true) := by
    simpa [neg9, neg8, neg10] using c32
  have unit228 : (z 228 = true) := by
    simpa [neg0, unit172] using c2826
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg9, neg0, unit172] using c2830
  have unit170 : (z 170 = true) := by
    simpa [neg7, neg0, unit228] using c2778
  have unit173 : (z 173 = true) := by
    simpa [unit172, neg8, unit228] using c28
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit171, unit170] using c2818
  have unit174 : (z 174 = true) := by
    simpa [unit173, neg10, unit172] using c80
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit171] using c13
  have unit175 : (z 175 = true) := by
    simpa [unit174, neg6, unit173] using c132
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit173] using c71
  have unit176 : (z 176 = true) := by
    simpa [unit175, neg5, unit174] using c182
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c118
  have unit177 : (z 177 = true) := by
    simpa [unit176, neg3, unit175] using c232
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg2, unit176, neg5] using c238
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c167
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, unit177, neg3] using c288
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit176] using c223
  have unit236 : (z 236 = true) := by
    simpa [unit235, unit234] using c333
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, neg1, unit292] using c344
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c268
  have unit178 : (z 178 = true) := by
    simpa [unit120, unit177, unit176] using c279
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c317
  have unit294 : ¬ (z 294 = true) := by
    simpa [neg11, unit236, unit292] using c396
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit179 : (z 179 = true) := by
    simpa [unit121, unit178, unit177] using c329
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit179] using c373
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit236, unit178] using c382
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit235, unit179] using c385
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit181 : (z 181 = true) := by
    simpa [unit123, unit180, unit179] using c429
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit180, unit236] using c438
  have unit182 : (z 182 = true) := by
    simpa [unit124, unit181, unit180] using c479
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit128 : (z 128 = true) := by
    simpa [unit125, unit124, unit182] using c3003
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit237] using c484
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit240 : (z 240 = true) := by
    simpa [unit296, unit238, unit182] using c535
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit239, unit125, unit181] using c530
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit183, unit239, unit240] using c586
  have unit298 : (z 298 = true) := by
    simpa [unit297, unit296] using c591
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit184, unit128] using c677
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit188 : (z 188 = true) := by
    simpa [unit130, unit187, unit186] using c779
  have unit302 : (z 302 = true) := by
    simpa [neg4, unit300, unit244] using c793
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg11, unit245, unit301] using c846
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit307 : (z 307 = true) := by
    simpa [neg11, unit304, unit248, neg4, unit245] using c3083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  simpa [unit306, unit305, unit307] using c1042

theorem derive57_3136 (z : ℕ → Bool)
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c14 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true))
    : ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 235 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 171 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit236 : (z 236 = true) := by
    simpa [neg2, neg3] using c333
  have unit179 : (z 179 = true) := by
    simpa [neg2, unit236, neg0] using c386
  have unit180 : (z 180 = true) := by
    simpa [neg1, neg0, unit236] using c437
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit236, unit180] using c381
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg2, neg4, unit179] using c330
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg3, neg5, unit178] using c280
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, neg5] using c224
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, neg6] using c72
  simpa [unit115, neg7, unit116] using c14

theorem derive57_3137 (z : ℕ → Bool)
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c633 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3095 : ¬ (z 244 = true) ∨ (z 241 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 345 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c892 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c941 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c3083 : (z 344 = true) ∨ (z 304 = true) ∨ (z 248 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ ¬ (z 245 = true))
    (c994 : (z 248 = true) ∨ (z 304 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 306 = true))
    (c1042 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 239 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit244 : (z 244 = true) := by
    simpa [neg1, neg6] using c784
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg8, neg6, neg2] using c846
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg8, neg7] using c98
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg0, neg1] using c684
  have unit186 : (z 186 = true) := by
    simpa [neg0, neg1, unit244] using c736
  have unit240 : (z 240 = true) := by
    simpa [unit241, neg0] using c633
  have unit302 : (z 302 = true) := by
    simpa [unit244, unit241, neg2, neg7, unit343, neg6] using c3095
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit303, unit302] using c892
  have unit305 : (z 305 = true) := by
    simpa [unit304, unit303] using c941
  have unit183 : (z 183 = true) := by
    simpa [unit241, unit240, neg3] using c587
  have unit182 : (z 182 = true) := by
    simpa [neg4, neg3, unit240] using c536
  have unit184 : (z 184 = true) := by
    simpa [unit183, unit240, unit182] using c582
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit186] using c676
  have unit187 : (z 187 = true) := by
    simpa [unit186, neg1, unit185] using c732
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit189 : (z 189 = true) := by
    simpa [unit188, neg6, unit187] using c832
  have unit190 : (z 190 = true) := by
    simpa [unit189, neg5, unit188] using c882
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, neg5] using c938
  have unit307 : (z 307 = true) := by
    simpa [neg8, unit304, unit248, unit343, neg6] using c3083
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit248, unit304, unit305] using c994
  simpa [unit306, unit305, unit307] using c1042

theorem derive57_3138 (z : ℕ → Bool)
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c3098 : (z 343 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 247 = true) ∨ (z 189 = true) ∨ (z 344 = true))
    : (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit247 : (z 247 = true) := by
    simpa [neg0, neg1, neg2] using c887
  simpa [neg3, neg1, unit247, neg0, neg4] using c3098

theorem derive57_3139 (z : ℕ → Bool)
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3138 : (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c3137 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 239 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c738 : (z 300 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3072 : ¬ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 244 = true) ∨ (z 300 = true))
    (c3073 : (z 186 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    : ¬ (z 243 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 298 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg8, neg7] using c98
  have unit189 : (z 189 = true) := by
    simpa [neg5, neg6, unit343, neg8] using c3138
  have unit244 : (z 244 = true) := by
    simpa [neg0, neg6] using c784
  have unit242 : (z 242 = true) := by
    simpa [neg0, neg1, neg2, neg4, neg5, neg6, neg7, neg8] using c3137
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg8, unit242, neg3] using c696
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit300, unit242, unit244] using c738
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg1] using c742
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit189, neg0, unit299, unit244, unit300] using c3072
  simpa [unit186, unit241, unit189, neg0, neg6, unit244] using c3073

theorem derive57_3140 (z : ℕ → Bool)
    (c675 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c425 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c624 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 126 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c722 : (z 186 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c520 : (z 68 = true) ∨ (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 126 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c466 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 66 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true))
    (c1021 : (z 78 = true) ∨ (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 134 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1077 : (z 250 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true))
    (c316 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 63 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1130 : (z 251 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c1171 : (z 81 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true))
    (c1222 : (z 196 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1278 : (z 140 = true) ∨ (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 198 = true))
    (c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1369 : (z 199 = true) ∨ (z 141 = true) ∨ (z 143 = true) ∨ ¬ (z 85 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1427 : (z 257 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1459 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1485 : (z 315 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1515 : (z 87 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 89 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1571 : (z 89 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c1560 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2679 : (z 168 = true) ∨ (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 224 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c1596 : (z 344 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1590 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1609 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c1621 : (z 90 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c2626 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2575 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2569 : (z 223 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1691 : (z 319 = true) ∨ (z 318 = true) ∨ (z 320 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1665 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 92 = true))
    (c1680 : (z 262 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2538 : (z 336 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2527 : (z 279 = true) ∨ (z 221 = true) ∨ (z 223 = true) ∨ ¬ (z 165 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c1684 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1710 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1721 : (z 92 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2480 : (z 278 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2422 : (z 220 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1733 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c1759 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c1771 : (z 93 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1786 : (z 207 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c1815 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 95 = true))
    (c1824 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 150 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2329 : (z 161 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1827 : (z 265 = true) ∨ (z 207 = true) ∨ (z 209 = true) ∨ ¬ (z 151 = true))
    (c1860 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c1871 : (z 95 = true) ∨ (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 151 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c1921 : (z 96 = true) ∨ (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 152 = true))
    (c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true))
    (c2269 : (z 217 = true) ∨ (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 103 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c2287 : (z 217 = true) ∨ (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 273 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1972 : (z 211 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2220 : (z 102 = true) ∨ (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 160 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c2177 : (z 272 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 158 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    : ¬ (z 183 = true) ∨ (z 186 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ ¬ (z 280 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit184 : (z 184 = true) := by
    simpa [neg4, neg1] using c675
  have unit130 : (z 130 = true) := by
    simpa [neg1, neg6, neg7] using c778
  have unit249 : (z 249 = true) := by
    simpa [neg9, neg10] using c983
  have unit181 : ¬ (z 181 = true) := by
    simpa [neg2, neg0] using c526
  have unit127 : (z 127 = true) := by
    simpa [neg4, unit184, neg0] using c629
  have unit126 : (z 126 = true) := by
    simpa [neg2, neg0, unit184] using c578
  have unit180 : (z 180 = true) := by
    simpa [neg11, unit181] using c425
  have unit123 : ¬ (z 123 = true) := by
    simpa [neg12, neg11, unit181] using c427
  have unit125 : (z 125 = true) := by
    simpa [unit126, neg0, unit127] using c573
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit184, unit126] using c624
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg11, unit180] using c376
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit130] using c718
  have unit72 : ¬ (z 72 = true) := by
    simpa [neg1, unit128, unit130] using c722
  have unit120 : (z 120 = true) := by
    simpa [unit178, neg14, neg15] using c279
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg4, unit127, unit129] using c672
  have unit131 : (z 131 = true) := by
    simpa [unit130, neg6, unit129] using c774
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit70 : (z 70 = true) := by
    simpa [unit71, unit72] using c659
  have unit132 : (z 132 = true) := by
    simpa [unit131, neg7, unit130] using c824
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit71, unit70, unit127] using c616
  have unit133 : (z 133 = true) := by
    simpa [unit132, neg13, unit131] using c874
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit69, unit70] using c560
  have unit134 : (z 134 = true) := by
    simpa [unit133, neg5, unit132] using c924
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg10, unit133, neg13] using c930
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit67 : (z 67 = true) := by
    simpa [unit68, unit69] using c509
  have unit124 : (z 124 = true) := by
    simpa [unit68, unit125, unit126] using c520
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg9, unit134, neg5] using c980
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit68, unit67, unit124] using c466
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit123, unit124] using c418
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, neg9, unit249] using c1036
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit66, unit67] using c410
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit123] using c367
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg3, neg8] using c1094
  have unit79 : (z 79 = true) := by
    simpa [unit78, unit77] using c1009
  have unit136 : (z 136 = true) := by
    simpa [unit78, unit135, unit134] using c1021
  have unit64 : (z 64 = true) := by
    simpa [unit65, unit66] using c359
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg14, unit121] using c273
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg8] using c1142
  have unit194 : (z 194 = true) := by
    simpa [unit250, unit192, unit136] using c1077
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit78, unit79, unit136] using c1065
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit65, unit64, unit121] using c316
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg15, unit120] using c223
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit194, unit136] using c1124
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit251, unit137, unit193] using c1130
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit80, unit79] using c1110
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit63, unit64] using c260
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg16, unit119] using c173
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1159
  have unit139 : (z 139 = true) := by
    simpa [unit81, unit138, unit137] using c1171
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg17, unit118] using c123
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, unit139] using c1215
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit196, unit82, unit138] using c1222
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit83, unit82] using c1260
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg18, unit117] using c71
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit140, unit196, unit197] using c1278
  have unit85 : (z 85 = true) := by
    simpa [unit84, unit83] using c1309
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit170 : (z 170 = true) := by
    simpa [neg20, neg21, unit115] using c2823
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit84, unit85, unit142] using c1365
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit143 : (z 143 = true) := by
    simpa [unit199, unit141, unit85] using c1369
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit86, unit85] using c1410
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit201 : (z 201 = true) := by
    simpa [unit257, unit199, unit143] using c1427
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit86] using c1459
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit169 : (z 169 = true) := by
    simpa [unit113, unit170, neg20] using c2770
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit257, unit201] using c1485
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit87, unit88, unit145] using c1515
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg23, unit112, unit170] using c2722
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit317 : (z 317 = true) := by
    simpa [neg22, unit315, unit259] using c1543
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit147 : (z 147 = true) := by
    simpa [unit89, unit146, unit145] using c1571
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit89, unit88] using c1560
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit168, neg23, neg19] using c2679
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg27, unit260, unit316] using c1596
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit317, unit259] using c1590
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit91 : (z 91 = true) := by
    simpa [unit90, unit89] using c1609
  have unit148 : (z 148 = true) := by
    simpa [unit90, unit147, unit146] using c1621
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit224, neg19] using c2626
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit224] using c2575
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit110, unit109, unit166] using c2566
  have unit165 : (z 165 = true) := by
    simpa [unit223, unit167, unit109] using c2569
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c2510
  have unit319 : ¬ (z 319 = true) := by
    simpa [unit318, unit317] using c1642
  have unit320 : (z 320 = true) := by
    simpa [unit319, unit318] using c1691
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit318, unit204, unit260] using c1638
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit90, unit91, unit148] using c1665
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit262, unit148, unit204] using c1680
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, neg26, neg24] using c2587
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg25, unit222, neg24] using c2538
  have unit164 : (z 164 = true) := by
    simpa [unit108, unit165, unit166] using c2520
  have unit221 : (z 221 = true) := by
    simpa [unit279, unit223, unit165] using c2527
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c1684
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit92, unit91] using c1710
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit206, unit205] using c1726
  have unit150 : (z 150 = true) := by
    simpa [unit92, unit149, unit148] using c1721
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit278, unit164, unit222] using c2480
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit220, unit106, unit164] using c2422
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit263, unit319, unit320] using c1744
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c1733
  have unit94 : (z 94 = true) := by
    simpa [unit93, unit92] using c1759
  have unit151 : (z 151 = true) := by
    simpa [unit93, unit150, unit149] using c1771
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit206] using c1775
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit163] using c2416
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit321, unit320] using c1792
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit207, unit263, unit264] using c1786
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit93, unit94, unit151] using c1815
  have unit152 : (z 152 = true) := by
    simpa [unit151, unit208, unit150] using c1824
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit161, unit219, unit218] using c2329
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit322, unit208, unit264] using c1838
  have unit209 : (z 209 = true) := by
    simpa [unit265, unit207, unit151] using c1827
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit95, unit94] using c1860
  have unit153 : (z 153 = true) := by
    simpa [unit95, unit152, unit151] using c1871
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit266, unit152, unit208] using c1880
  have unit97 : (z 97 = true) := by
    simpa [unit96, unit95] using c1909
  have unit154 : (z 154 = true) := by
    simpa [unit96, unit153, unit152] using c1921
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit104, unit103, unit160] using c2266
  have unit159 : (z 159 = true) := by
    simpa [unit217, unit161, unit103] using c2269
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit103] using c2210
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit217, unit275, unit274] using c2287
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c1926
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit211, unit97, unit153] using c1972
  have unit158 : (z 158 = true) := by
    simpa [unit102, unit159, unit160] using c2220
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit273, unit274] using c2234
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c2018
  have unit214 : (z 214 = true) := by
    simpa [unit272, unit216, unit158] using c2177
  simpa [unit156, unit157, unit214, unit158] using c2123

theorem derive57_3141 (z : ℕ → Bool)
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c423 : (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 124 = true))
    (c474 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 123 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c372 : (z 179 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c774 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 129 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c2673 : (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 169 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2677 : (z 282 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2623 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true))
    (c2630 : (z 281 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c1036 : (z 192 = true) ∨ (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 250 = true))
    (c2570 : (z 109 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c2522 : (z 222 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2495 : (z 278 = true) ∨ (z 336 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 334 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c2446 : (z 343 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 335 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1169 : (z 195 = true) ∨ (z 137 = true) ∨ (z 139 = true) ∨ ¬ (z 81 = true))
    (c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c2391 : (z 333 = true) ∨ (z 332 = true) ∨ (z 334 = true))
    (c1186 : (z 195 = true) ∨ (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 253 = true))
    (c1227 : (z 253 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1224 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c2369 : (z 219 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 105 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1280 : (z 254 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1322 : (z 198 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2345 : (z 275 = true) ∨ (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 331 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c2327 : (z 275 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 161 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1336 : (z 198 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c1341 : (z 312 = true) ∨ (z 311 = true) ∨ (z 313 = true))
    (c1394 : (z 256 = true) ∨ (z 312 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 314 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c1465 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 88 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1428 : (z 143 = true) ∨ (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 201 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c1486 : (z 201 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1469 : (z 201 = true) ∨ (z 143 = true) ∨ (z 145 = true) ∨ ¬ (z 87 = true))
    (c2072 : (z 213 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c1544 : (z 259 = true) ∨ (z 315 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 317 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2029 : (z 155 = true) ∨ (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 211 = true))
    (c2961 : ¬ (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 212 = true) ∨ (z 213 = true) ∨ ¬ (z 156 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c1577 : (z 260 = true) ∨ (z 202 = true) ∨ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1919 : (z 210 = true) ∨ (z 152 = true) ∨ (z 154 = true) ∨ ¬ (z 96 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1635 : (z 318 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1937 : (z 210 = true) ∨ (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 266 = true))
    (c1873 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 153 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1787 : (z 207 = true) ∨ (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 263 = true))
    : ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 130 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit249 : (z 249 = true) := by
    simpa [neg10, neg11] using c983
  have unit280 : (z 280 = true) := by
    simpa [neg27, neg24] using c2633
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg12, neg0] using c376
  have unit123 : (z 123 = true) := by
    simpa [neg12, neg0, neg2] using c428
  have unit124 : (z 124 = true) := by
    simpa [neg4, neg2, neg0] using c479
  have unit120 : (z 120 = true) := by
    simpa [unit178, neg14, neg15] using c279
  have unit122 : (z 122 = true) := by
    simpa [unit123, neg0, unit124] using c423
  have unit125 : (z 125 = true) := by
    simpa [unit124, neg2, unit123] using c474
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit122] using c318
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit178, unit120, unit122] using c322
  have unit65 : ¬ (z 65 = true) := by
    simpa [neg12, unit121, unit123] using c372
  have unit119 : (z 119 = true) := by
    simpa [unit120, neg14, unit121] using c273
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c309
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c359
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg15, unit120] using c223
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, unit120] using c266
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit123] using c415
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg16, unit119] using c173
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg17, unit118] using c123
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit126 : (z 126 = true) := by
    simpa [unit68, unit125, unit124] using c521
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg18, unit117] using c71
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit126] using c565
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg1, unit126] using c618
  have unit170 : (z 170 = true) := by
    simpa [neg20, neg21, unit115] using c2823
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit129 : (z 129 = true) := by
    simpa [unit128, neg1] using c667
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit59] using c5
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit131 : (z 131 = true) := by
    simpa [neg3, neg7, unit129] using c774
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, unit114, neg20] using c2816
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit132 : (z 132 = true) := by
    simpa [unit131, neg8, neg3] using c824
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, unit114] using c2760
  have unit169 : (z 169 = true) := by
    simpa [unit113, unit170, neg20] using c2770
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit133 : (z 133 = true) := by
    simpa [unit132, neg13, unit131] using c874
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit168 : (z 168 = true) := by
    simpa [unit112, unit169, unit170] using c2720
  have unit167 : (z 167 = true) := by
    simpa [unit168, neg19, unit169] using c2673
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit134 : (z 134 = true) := by
    simpa [unit133, neg6, unit132] using c924
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg11, unit133, neg13] using c930
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit224 : (z 224 = true) := by
    simpa [neg24, neg23, unit168] using c2677
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit224, unit168] using c2623
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg27, unit167, neg19] using c2630
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg10, unit134, neg6] using c980
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, neg27, unit280] using c2587
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit192, neg10, unit249] using c1036
  have unit165 : (z 165 = true) := by
    simpa [unit109, unit166, unit167] using c2570
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit77, unit78, unit135] using c1015
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit79, unit78] using c1060
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg5, neg9] using c1094
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit222, unit108, unit166] using c2522
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit165] using c2516
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit278, neg26, neg25] using c2495
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit136, unit192, unit193] using c1078
  have unit81 : (z 81 = true) := by
    simpa [unit80, unit79] using c1109
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg9] using c1142
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit164, unit222, unit221] using c2479
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c2460
  have unit333 : ¬ (z 333 = true) := by
    simpa [neg22, unit277, neg25] using c2446
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  have unit139 : (z 139 = true) := by
    simpa [unit195, unit137, unit81] using c1169
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit80, unit81, unit138] using c1165
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit332 : (z 332 = true) := by
    simpa [unit333, unit334] using c2391
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit195, unit251, unit252] using c1186
  have unit197 : (z 197 = true) := by
    simpa [unit253, unit195, unit139] using c1227
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit196, unit138] using c1224
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit82, unit81] using c1210
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1259
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit162] using c2366
  have unit161 : (z 161 = true) := by
    simpa [unit219, unit163, unit105] using c2369
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit253, unit309, unit310] using c1244
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit252] using c1234
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit197, unit139] using c1274
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit254, unit140, unit196] using c1280
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit198, unit84, unit140] using c1322
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit141] using c1315
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit275, unit333, unit332] using c2345
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit217 : (z 217 = true) := by
    simpa [unit275, unit219, unit161] using c2327
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit218, unit162] using c2323
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit312 : ¬ (z 312 = true) := by
    simpa [unit311, unit310] using c1292
  have unit255 : (z 255 = true) := by
    simpa [unit311, unit253, unit197] using c1285
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit198, unit254, unit255] using c1336
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit85, unit84] using c1360
  have unit87 : (z 87 = true) := by
    simpa [unit86, unit85] using c1409
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg22, unit274, unit332] using c2296
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit313 : (z 313 = true) := by
    simpa [unit312, unit311] using c1341
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit256, unit312, unit313] using c1394
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit86, unit87, unit144] using c1465
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit272, unit158, unit216] using c2180
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit143, unit199, unit200] using c1428
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit316 : (z 316 = true) := by
    simpa [unit315, unit314] using c1491
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit201, unit257, unit258] using c1486
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit145 : (z 145 = true) := by
    simpa [unit201, unit143, unit87] using c1469
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit213, unit99, unit157] using c2072
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit213, unit271, unit270] using c2087
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit259, unit315, unit316] using c1544
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit155, unit156] using c2018
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit155] using c1967
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit155, unit213, unit212] using c2029
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit212, unit213, unit156] using c2961
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c1583
  have unit204 : (z 204 = true) := by
    simpa [unit260, unit202, unit146] using c1577
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit152 : (z 152 = true) := by
    simpa [unit210, unit154, unit96] using c1919
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit317] using c1641
  have unit262 : (z 262 = true) := by
    simpa [unit318, unit260, unit204] using c1635
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit210, unit268, unit267] using c1937
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit209, unit153] using c1873
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c1833
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit265, unit151, unit209] using c1830
  simpa [unit207, unit265, unit264, unit263] using c1787

theorem derive57_3142 (z : ℕ → Bool)
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c477 : (z 238 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 124 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    : (z 180 = true) ∨ (z 182 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit178 : (z 178 = true) := by
    simpa [neg2, neg0] using c375
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg3, neg0, neg1] using c477
  have unit121 : (z 121 = true) := by
    simpa [neg2, unit178, neg5] using c329
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg4, neg6, unit178] using c280
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, unit178] using c323
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  simpa [unit123, unit122, unit124] using c417

theorem derive57_3143 (z : ℕ → Bool)
    (c526 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c627 : (z 241 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 127 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c3141 : ¬ (z 180 = true) ∨ (z 127 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 130 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true))
    (c778 : (z 130 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    : ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg2, neg0] using c526
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg4] using c625
  have unit127 : ¬ (z 127 = true) := by
    simpa [neg5, unit183, neg4] using c627
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg4, unit184] using c676
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg1, unit127, neg0, neg2, neg3, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27] using c3141
  simpa [unit130, unit186, neg7, neg8] using c778

theorem derive57_3144 (z : ℕ → Bool)
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c591 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c98 : (z 344 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 345 = true))
    (c3138 : (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 343 = true) ∨ (z 344 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c846 : (z 344 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c888 : (z 303 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c3082 : ¬ (z 301 = true) ∨ (z 307 = true) ∨ (z 343 = true) ∨ (z 248 = true) ∨ (z 344 = true))
    (c3139 : ¬ (z 243 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 298 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 345 = true) ∨ (z 344 = true))
    (c789 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 245 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c836 : (z 188 = true) ∨ (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 246 = true))
    (c839 : (z 244 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 246 = true))
    (c696 : (z 344 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c742 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c944 : (z 247 = true) ∨ (z 303 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 305 = true))
    (c643 : (z 343 = true) ∨ (z 297 = true) ∨ (z 299 = true) ∨ ¬ (z 241 = true))
    (c685 : (z 299 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 185 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c535 : (z 296 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 182 = true))
    (c3142 : (z 180 = true) ∨ (z 182 = true) ∨ (z 179 = true) ∨ (z 238 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c3143 : ¬ (z 181 = true) ∨ ¬ (z 180 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ (z 241 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c3140 : ¬ (z 183 = true) ∨ (z 186 = true) ∨ (z 182 = true) ∨ (z 306 = true) ∨ (z 185 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 307 = true) ∨ (z 248 = true) ∨ (z 247 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ (z 343 = true) ∨ (z 226 = true) ∨ ¬ (z 280 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true))
    (c780 : (z 244 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c577 : (z 240 = true) ∨ (z 182 = true) ∨ (z 184 = true) ∨ ¬ (z 126 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    : ¬ (z 301 = true) ∨ (z 179 = true) ∨ (z 237 = true) ∨ (z 297 = true) ∨ (z 296 = true) ∨ (z 238 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 345 = true) ∨ (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 335 = true) ∨ (z 336 = true) ∨ (z 281 = true) ∨ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23⟩
  have unit239 : (z 239 = true) := by
    simpa [neg5, neg2] using c483
  have unit298 : (z 298 = true) := by
    simpa [neg3, neg4] using c591
  have unit343 : ¬ (z 343 = true) := by
    simpa [neg23, neg17] using c98
  have unit189 : (z 189 = true) := by
    simpa [neg6, neg7, unit343, neg23] using c3138
  have unit280 : (z 280 = true) := by
    simpa [neg22, neg19] using c2633
  have unit303 : ¬ (z 303 = true) := by
    simpa [neg23, neg7, neg0] using c846
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit303, unit189, neg7] using c888
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, neg6] using c934
  have unit307 : (z 307 = true) := by
    simpa [neg0, unit343, unit248, neg23] using c3082
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg0, unit239, unit298, neg5, neg6, neg7, neg17, neg23] using c3139
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, neg0, neg7] using c789
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c733
  have unit188 : (z 188 = true) := by
    simpa [unit244, neg7, neg6] using c836
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, neg7, neg6] using c839
  have unit300 : ¬ (z 300 = true) := by
    simpa [neg23, unit242, unit298] using c696
  have unit187 : (z 187 = true) := by
    simpa [unit188, neg7, unit189] using c831
  have unit190 : (z 190 = true) := by
    simpa [unit189, neg6, unit188] using c882
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit300, neg0] using c742
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit247, unit303, unit304] using c944
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit343, neg3, unit299] using c643
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit299, unit241, unit243] using c685
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c634
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg4, neg5, unit240] using c535
  have unit180 : (z 180 = true) := by
    simpa [unit182, neg1, neg5, neg8, neg9, neg10] using c3142
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit182, unit306, unit185, unit241, unit190, unit187, unit188, unit307, unit248, unit247, neg1, unit189, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, unit343, neg18, neg19, neg20, neg21, neg22] using c3143
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit181] using c525
  have unit186 : (z 186 = true) := by
    simpa [unit183, unit182, unit306, unit185, unit190, unit187, unit188, unit307, unit248, unit247, neg1, neg2, unit189, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, unit343, neg18, unit280, neg21, neg22, neg23] using c3140
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit244, unit186, unit188] using c780
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c676
  have unit129 : (z 129 = true) := by
    simpa [unit185, unit186, unit187] using c728
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit240, unit182, unit184] using c577
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit130, unit129, unit186] using c724
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit128, unit129] using c668
  simpa [unit127, unit126, unit128] using c617

theorem derive57_3146 (z : ℕ → Bool)
    (c434 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c438 : (z 294 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c382 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 178 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit237 : (z 237 = true) := by
    simpa [neg2, neg0] using c434
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg1, neg2, neg0] using c438
  have unit179 : (z 179 = true) := by
    simpa [neg3, neg2, unit237] using c386
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit180, unit179, neg2] using c382
  simpa [unit178, neg4, unit179] using c326
