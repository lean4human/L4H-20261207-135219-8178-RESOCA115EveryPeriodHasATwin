import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-57 window. -/

theorem derive57_3241 (z : ℕ → Bool)
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c429 : (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c378 : (z 122 = true) ∨ (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 180 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c424 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 122 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c216 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 61 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c160 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c471 : (z 67 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c515 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 69 = true))
    (c522 : (z 182 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c64 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 58 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c578 : (z 126 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c6 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 59 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c609 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c617 : (z 127 = true) ∨ (z 126 = true) ∨ (z 128 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c665 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 72 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c669 : (z 185 = true) ∨ (z 127 = true) ∨ (z 129 = true) ∨ ¬ (z 71 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c2766 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 112 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c721 : (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c2659 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c2670 : (z 111 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c815 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 75 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2623 : (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 168 = true))
    (c2627 : (z 281 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 167 = true))
    (c2616 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2580 : (z 280 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2573 : (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 167 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c909 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2509 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c965 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 78 = true))
    (c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2891 : ¬ (z 224 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 228 = true) ∨ (z 225 = true) ∨ (z 222 = true))
    (c2466 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 106 = true))
    (c2410 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 107 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c2359 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1059 : (z 79 = true) ∨ (z 78 = true) ∨ (z 80 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2316 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 103 = true))
    (c2319 : (z 218 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 104 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1119 : (z 194 = true) ∨ (z 136 = true) ∨ (z 138 = true) ∨ ¬ (z 80 = true))
    (c1115 : (z 79 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 81 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2270 : (z 103 = true) ∨ (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 161 = true))
    (c2260 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 104 = true))
    (c2209 : (z 102 = true) ∨ (z 101 = true) ∨ (z 103 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1209 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c1221 : (z 82 = true) ∨ (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 138 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2166 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 100 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1265 : (z 82 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 84 = true))
    (c1272 : (z 197 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1310 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2110 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2059 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1359 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1378 : (z 142 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2016 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 97 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1419 : (z 200 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 86 = true))
    (c1415 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 87 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c1960 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c1909 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2022 : (z 212 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1917 : (z 153 = true) ∨ (z 152 = true) ∨ (z 154 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1875 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c1869 : (z 209 = true) ∨ (z 151 = true) ∨ (z 153 = true) ∨ ¬ (z 95 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    : ¬ (z 180 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit303 : (z 303 = true) := by
    simpa [neg1, neg2] using c841
  have unit176 : (z 176 = true) := by
    simpa [neg17, neg18] using c3240
  have unit119 : (z 119 = true) := by
    simpa [neg4, unit176, neg18] using c229
  have unit179 : (z 179 = true) := by
    simpa [neg17, neg4] using c325
  have unit282 : (z 282 = true) := by
    simpa [neg10, neg12] using c2733
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg6, neg0] using c476
  have unit123 : (z 123 = true) := by
    simpa [neg6, neg0, unit179] using c429
  have unit122 : (z 122 = true) := by
    simpa [neg17, unit179, neg0] using c378
  have unit183 : (z 183 = true) := by
    simpa [unit182, neg6] using c525
  have unit121 : (z 121 = true) := by
    simpa [unit122, unit179, unit123] using c373
  have unit124 : (z 124 = true) := by
    simpa [unit123, neg0, unit122] using c424
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit121] using c268
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg4, unit119, unit121] using c272
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit176, unit120] using c223
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg17, unit120, unit122] using c322
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg18, unit119] using c173
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c309
  have unit62 : (z 62 = true) := by
    simpa [unit63, unit64] using c259
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg16, unit118] using c123
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit122] using c365
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit63, unit62, unit119] using c216
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg15, unit117] using c71
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c410
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit61, unit62] using c160
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg13, unit116] using c19
  have unit125 : (z 125 = true) := by
    simpa [unit67, unit124, unit123] using c471
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c459
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit61] using c109
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg14, unit115] using c2823
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit125] using c515
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit182, unit68, unit124] using c522
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit60, unit59, unit116] using c64
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg11, unit171] using c2773
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg12, unit170, neg14] using c2780
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit69, unit68] using c560
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit126, unit182, unit183] using c578
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit58, unit59] using c6
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg10, unit169, neg11] using c2730
  have unit71 : (z 71 = true) := by
    simpa [unit70, unit69] using c609
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit184, unit183] using c626
  have unit186 : (z 186 = true) := by
    simpa [unit184, unit183] using c3024
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit184, neg7, neg5] using c636
  have unit128 : (z 128 = true) := by
    simpa [unit127, unit126] using c617
  have unit113 : (z 113 = true) := by
    simpa [unit114, unit58] using c2809
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, neg10, unit282] using c2687
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit70, unit71, unit128] using c665
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit72, unit71] using c710
  have unit129 : (z 129 = true) := by
    simpa [unit185, unit127, unit71] using c669
  have unit244 : (z 244 = true) := by
    simpa [neg3, unit242] using c733
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit114, unit113, unit170] using c2766
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg9, unit224, unit282] using c2638
  have unit130 : (z 130 = true) := by
    simpa [unit72, unit129, unit128] using c721
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit72] using c759
  have unit187 : (z 187 = true) := by
    simpa [neg3, unit185, unit129] using c727
  have unit168 : (z 168 = true) := by
    simpa [unit112, unit169, unit170] using c2720
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit112, unit113] using c2710
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, neg9, neg8] using c2595
  have unit131 : (z 131 = true) := by
    simpa [unit73, unit130, unit129] using c771
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit245 : (z 245 = true) := by
    simpa [neg2, neg3, unit187] using c785
  have unit110 : (z 110 = true) := by
    simpa [unit111, unit112] using c2659
  have unit167 : (z 167 = true) := by
    simpa [unit111, unit168, unit169] using c2670
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg19, unit279, neg8] using c2546
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit188, unit130] using c824
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit73, unit74, unit131] using c815
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg1, unit188, unit244] using c838
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit224, unit168] using c2623
  have unit223 : (z 223 = true) := by
    simpa [unit281, unit225, unit167] using c2627
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit111, unit110, unit167] using c2616
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit75, unit74] using c860
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, neg1, unit303] using c894
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit280, unit166, unit224] using c2580
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit223, unit167] using c2573
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit109, unit110] using c2560
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit75] using c909
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit222, unit223] using c2526
  have unit164 : (z 164 = true) := by
    simpa [unit108, unit165, unit166] using c2520
  have unit107 : (z 107 = true) := by
    simpa [unit108, unit109] using c2509
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, unit247, unit248] using c986
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit76, unit77, unit134] using c965
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit191, unit77, unit133] using c972
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit220 : (z 220 = true) := by
    simpa [unit221, unit222] using c2475
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit224, unit164, unit221, neg14, unit225, unit222] using c2891
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit108, unit107, unit164] using c2466
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit106, unit107] using c2410
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit78, unit77] using c1010
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit135, unit191, unit192] using c1028
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg19, unit276, unit334] using c2396
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit163, unit221, unit220] using c2429
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit106] using c2359
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit80 : (z 80 = true) := by
    simpa [unit79, unit78] using c1059
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit105, unit104, unit161] using c2316
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit162, unit104] using c2319
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit138 : (z 138 = true) := by
    simpa [unit194, unit136, unit80] using c1119
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit79, unit80, unit137] using c1115
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit81, unit80] using c1160
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit159 : (z 159 = true) := by
    simpa [unit103, unit160, unit161] using c2270
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit103, unit104] using c2260
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit103] using c2209
  have unit216 : (z 216 = true) := by
    simpa [unit274, unit218, unit160] using c2277
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit195, unit137] using c1174
  have unit83 : (z 83 = true) := by
    simpa [unit82, unit81] using c1209
  have unit140 : (z 140 = true) := by
    simpa [unit82, unit139, unit138] using c1221
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit194, unit138] using c1177
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit158] using c2166
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit253, unit139, unit195] using c1230
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit82, unit83, unit140] using c1265
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit197, unit83, unit139] using c1272
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit84, unit83] using c1310
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg19, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit330, unit274, unit216] using c2235
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2110
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2059
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, unit253, unit254] using c1286
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit86 : (z 86 = true) := by
    simpa [unit85, unit84] using c1359
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit142, unit198, unit199] using c1378
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit155] using c2016
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit144 : (z 144 = true) := by
    simpa [unit200, unit142, unit86] using c1419
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, unit143] using c1415
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit271, unit157, unit215] using c2130
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c1960
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit145 : (z 145 = true) := by
    simpa [unit87, unit144, unit143] using c1471
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c1909
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit201, unit145] using c1527
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit212, unit98, unit156] using c2022
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit154, unit212, unit211] using c1979
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit154, unit155] using c1968
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit210, unit211] using c1926
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit154] using c1917
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit316] using c1591
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit209, unit267, unit266] using c1887
  have unit208 : (z 208 = true) := by
    simpa [unit209, unit210] using c1875
  have unit151 : (z 151 = true) := by
    simpa [unit209, unit153, unit95] using c1869
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit150 : (z 150 = true) := by
    simpa [unit151, unit208, unit152] using c1823
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  simpa [unit264, unit150, unit206, unit208] using c1780

theorem derive57_3242 (z : ℕ → Bool)
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c472 : (z 181 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c416 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 65 = true))
    (c460 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c509 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c266 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 62 = true))
    (c565 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 70 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c621 : (z 70 = true) ∨ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true))
    (c610 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c659 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c671 : (z 71 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c116 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 59 = true))
    (c715 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 73 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c727 : (z 243 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 129 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c771 : (z 73 = true) ∨ (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 129 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c809 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c821 : (z 74 = true) ∨ (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 130 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2816 : (z 58 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 113 = true))
    (c865 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 76 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2760 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c910 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c921 : (z 76 = true) ∨ (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 132 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2709 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c2720 : (z 112 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c959 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2672 : (z 225 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c2666 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 110 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c1015 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 79 = true))
    (c1027 : (z 249 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2559 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c1060 : (z 79 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 80 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2519 : (z 222 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 108 = true))
    (c2516 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 107 = true))
    (c2460 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c1121 : (z 80 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2420 : (z 106 = true) ∨ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 164 = true))
    (c2409 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c1172 : (z 195 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1165 : (z 80 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 82 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2372 : (z 219 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c2366 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 104 = true))
    (c2310 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c1228 : (z 139 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1210 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c1259 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2259 : (z 103 = true) ∨ (z 102 = true) ∨ (z 104 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1319 : (z 198 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 84 = true))
    (c1315 : (z 83 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 85 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2267 : (z 160 = true) ∨ (z 159 = true) ∨ (z 161 = true))
    (c2219 : (z 216 = true) ∨ (z 158 = true) ∨ (z 160 = true) ∨ ¬ (z 102 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1385 : (z 313 = true) ∨ (z 255 = true) ∨ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1360 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2216 : (z 103 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 101 = true))
    (c2177 : (z 272 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 158 = true))
    (c1377 : (z 256 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1424 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 142 = true))
    (c1409 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2160 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2170 : (z 101 = true) ∨ (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 159 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1474 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 143 = true))
    (c1465 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 88 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2127 : (z 271 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 157 = true))
    (c2109 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c2120 : (z 100 = true) ∨ (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 158 = true))
    (c2066 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 98 = true))
    (c1482 : (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1510 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1521 : (z 88 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c2085 : (z 327 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 213 = true))
    (c2081 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 214 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2010 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c1532 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 201 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1559 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c1571 : (z 89 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c1959 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1615 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 91 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1980 : (z 268 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1922 : (z 210 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1638 : (z 318 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1630 : (z 261 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 205 = true))
    (c1660 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c1671 : (z 91 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c1680 : (z 262 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 206 = true))
    (c1721 : (z 92 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c1725 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c1774 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 149 = true))
    : ¬ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 185 = true) ∨ ¬ (z 125 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ ¬ (z 119 = true) ∨ (z 181 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26⟩
  have unit303 : (z 303 = true) := by
    simpa [neg9, neg10] using c841
  have unit282 : (z 282 = true) := by
    simpa [neg16, neg18] using c2733
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg8, neg0] using c368
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg13, neg0, neg7] using c472
  have unit66 : (z 66 = true) := by
    simpa [neg8, neg0, neg1] using c420
  have unit120 : (z 120 = true) := by
    simpa [unit121, neg8] using c317
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit67, unit66, neg0] using c416
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c460
  have unit118 : (z 118 = true) := by
    simpa [neg12, neg23, unit120] using c223
  have unit63 : (z 63 = true) := by
    simpa [unit121, unit120, neg12] using c271
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c360
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c509
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg25, neg12] using c173
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, unit120] using c266
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, neg4] using c565
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg22, unit118] using c123
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c210
  have unit128 : (z 128 = true) := by
    simpa [unit70, neg2, neg4] using c621
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c610
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg21, unit117] using c71
  have unit60 : (z 60 = true) := by
    simpa [unit61, unit62] using c159
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c659
  have unit129 : (z 129 = true) := by
    simpa [unit71, unit128, neg2] using c671
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg19, unit116] using c19
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit61, unit60, unit117] using c116
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit129] using c715
  have unit130 : (z 130 = true) := by
    simpa [unit129, neg5, unit128] using c724
  have unit187 : (z 187 = true) := by
    simpa [neg11, neg6, unit129] using c727
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg20, unit115] using c2823
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit60] using c58
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c760
  have unit131 : (z 131 = true) := by
    simpa [unit73, unit130, unit129] using c771
  have unit188 : (z 188 = true) := by
    simpa [unit187, neg3, neg5] using c782
  have unit245 : (z 245 = true) := by
    simpa [neg10, neg11, unit187] using c785
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg17, unit171] using c2773
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg18, unit170, neg20] using c2780
  have unit114 : (z 114 = true) := by
    simpa [unit58, unit59] using c5
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c809
  have unit132 : (z 132 = true) := by
    simpa [unit74, unit131, unit130] using c821
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg9, unit188, neg3] using c838
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg16, unit169, neg17] using c2730
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit58, unit114, unit171] using c2816
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit132] using c865
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit246, unit132, unit188] using c880
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit189, unit131] using c874
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit246, unit245] using c884
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, neg9, unit303] using c894
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, neg16, unit282] using c2687
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit113, unit114] using c2760
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c910
  have unit134 : (z 134 = true) := by
    simpa [unit76, unit133, unit132] using c921
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, unit189] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit246] using c933
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg15, unit224, unit282] using c2638
  have unit111 : (z 111 = true) := by
    simpa [unit112, unit113] using c2709
  have unit168 : (z 168 = true) := by
    simpa [unit112, unit169, unit170] using c2720
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c959
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, unit247, unit248] using c986
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, neg15, neg14] using c2595
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit225, unit111, unit169] using c2672
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit112, unit111, unit168] using c2666
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit110, unit111] using c2610
  have unit79 : ¬ (z 79 = true) := by
    simpa [unit77, unit78, unit135] using c1015
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit191, unit135] using c1027
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit192, unit134] using c1024
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit193, unit135] using c1074
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg26, unit279, neg14] using c2546
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, unit225, unit224] using c2629
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit108 : (z 108 = true) := by
    simpa [unit109, unit110] using c2559
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit79, unit78] using c1060
  have unit251 : (z 251 = true) := by
    simpa [unit307, unit249, unit193] using c1085
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit164 : (z 164 = true) := by
    simpa [unit222, unit166, unit108] using c2519
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit109, unit108, unit165] using c2516
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit107, unit108] using c2460
  have unit138 : (z 138 = true) := by
    simpa [unit80, unit137, unit136] using c1121
  have unit81 : (z 81 = true) := by
    simpa [unit80, unit79] using c1109
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit220 : (z 220 = true) := by
    simpa [unit278, unit222, unit164] using c2477
  have unit162 : (z 162 = true) := by
    simpa [unit106, unit163, unit164] using c2420
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit107] using c2409
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit195, unit81, unit137] using c1172
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit80, unit81, unit138] using c1165
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit194, unit138] using c1177
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit219, unit105, unit163] using c2372
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit106, unit105, unit162] using c2366
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit104, unit105] using c2310
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit139, unit195, unit196] using c1228
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit82, unit81] using c1210
  have unit84 : (z 84 = true) := by
    simpa [unit83, unit82] using c1259
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg26, unit276, unit334] using c2396
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit161, unit162] using c2318
  have unit102 : (z 102 = true) := by
    simpa [unit103, unit104] using c2259
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit197, unit196] using c1276
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, unit253, unit254] using c1286
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit142 : (z 142 = true) := by
    simpa [unit198, unit140, unit84] using c1319
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit83, unit84, unit141] using c1315
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit160, unit218, unit217] using c2279
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit161] using c2267
  have unit158 : (z 158 = true) := by
    simpa [unit216, unit160, unit102] using c2219
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit257 : (z 257 = true) := by
    simpa [unit313, unit255, unit199] using c1385
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit85, unit84] using c1360
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit216, unit274, unit273] using c2237
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit216, unit217] using c2226
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit103, unit102, unit159] using c2216
  have unit214 : (z 214 = true) := by
    simpa [unit272, unit216, unit158] using c2177
  have unit200 : (z 200 = true) := by
    simpa [unit256, unit198, unit142] using c1377
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit200, unit142] using c1424
  have unit87 : (z 87 = true) := by
    simpa [unit86, unit85] using c1409
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg26, unit273, unit331] using c2246
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit101, unit102] using c2160
  have unit157 : (z 157 = true) := by
    simpa [unit101, unit158, unit159] using c2170
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit201, unit143] using c1474
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit86, unit87, unit144] using c1465
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit213 : (z 213 = true) := by
    simpa [unit271, unit215, unit157] using c2127
  have unit99 : (z 99 = true) := by
    simpa [unit100, unit101] using c2109
  have unit156 : (z 156 = true) := by
    simpa [unit100, unit157, unit158] using c2120
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit156] using c2066
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit258, unit200] using c1482
  have unit316 : (z 316 = true) := by
    simpa [neg26, unit314, unit258] using c1493
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit88, unit87] using c1510
  have unit146 : (z 146 = true) := by
    simpa [unit88, unit145, unit144] using c1521
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg26, unit270, unit328] using c2096
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit216, unit271, unit326] using c2985
  have unit269 : (z 269 = true) := by
    simpa [unit327, unit271, unit213] using c2085
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit270, unit214] using c2081
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2010
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit259, unit201] using c1532
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg24, unit259, unit315] using c1546
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit90 : (z 90 = true) := by
    simpa [unit89, unit88] using c1559
  have unit147 : (z 147 = true) := by
    simpa [unit89, unit146, unit145] using c1571
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit212, unit156] using c2023
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c1959
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit317, unit203, unit259] using c1588
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit89, unit90, unit147] using c1615
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit268, unit154, unit212] using c1980
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit210, unit96, unit154] using c1922
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit318, unit204, unit260] using c1638
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit261, unit147, unit203] using c1630
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit91, unit90] using c1660
  have unit149 : (z 149 = true) := by
    simpa [unit91, unit148, unit147] using c1671
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit152, unit153] using c1868
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit262, unit148, unit204] using c1680
  have unit150 : (z 150 = true) := by
    simpa [unit92, unit149, unit148] using c1721
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit205] using c1725
  simpa [unit151, unit150, unit207, unit149] using c1774

theorem derive57_3243 (z : ℕ → Bool)
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c687 : (z 185 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c3024 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ (z 186 = true))
    (c579 : (z 126 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c574 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 125 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3242 : ¬ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 186 = true) ∨ (z 185 = true) ∨ ¬ (z 125 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ ¬ (z 119 = true) ∨ (z 181 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c470 : (z 67 = true) ∨ (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 125 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c209 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c166 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 60 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c510 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c57 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c559 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c615 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 71 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c12 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c622 : (z 184 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c660 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c709 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2759 : (z 113 = true) ∨ (z 112 = true) ∨ (z 114 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c765 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 74 = true))
    (c769 : (z 187 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 73 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2716 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2722 : (z 226 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c3059 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ (z 189 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c810 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c821 : (z 74 = true) ∨ (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 130 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2660 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c2968 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ (z 109 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c859 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c871 : (z 75 = true) ∨ (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 131 = true))
    (c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2629 : (z 167 = true) ∨ (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 223 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c915 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 77 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c2569 : (z 223 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 109 = true))
    (c2566 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 108 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c960 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c971 : (z 77 = true) ∨ (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 133 = true))
    (c982 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 190 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2520 : (z 108 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1009 : (z 78 = true) ∨ (z 77 = true) ∨ (z 79 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1072 : (z 193 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2459 : (z 107 = true) ∨ (z 106 = true) ∨ (z 108 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1065 : (z 78 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 80 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2416 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 105 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1110 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 81 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2898 : ¬ (z 166 = true) ∨ (z 160 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 167 = true) ∨ (z 222 = true))
    (c2370 : (z 105 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c2360 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1159 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2309 : (z 104 = true) ∨ (z 103 = true) ∨ (z 105 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1215 : (z 81 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 83 = true))
    (c1219 : (z 196 = true) ∨ (z 138 = true) ∨ (z 140 = true) ∨ ¬ (z 82 = true))
    (c1260 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2266 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 102 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1271 : (z 83 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1321 : (z 84 = true) ∨ (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 140 = true))
    (c1309 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c2173 : (z 157 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 159 = true))
    (c2159 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c1327 : (z 255 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1374 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 141 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1365 : (z 84 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 86 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2123 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 158 = true))
    (c2116 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 99 = true))
    (c2060 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1475 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1421 : (z 86 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    (c1410 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2070 : (z 99 = true) ∨ (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 157 = true))
    (c2009 : (z 98 = true) ∨ (z 97 = true) ∨ (z 99 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1471 : (z 87 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2020 : (z 98 = true) ∨ (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 156 = true))
    (c1966 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 96 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1524 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1910 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1574 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1859 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c1624 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 146 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1870 : (z 95 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1674 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 147 = true))
    (c1768 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c1822 : (z 208 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    : (z 185 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit125 : (z 125 = true) := by
    simpa [neg9, neg2, neg1] using c528
  have unit303 : (z 303 = true) := by
    simpa [neg4, neg5] using c841
  have unit119 : (z 119 = true) := by
    simpa [neg7, neg19, neg21] using c229
  have unit282 : (z 282 = true) := by
    simpa [neg12, neg14] using c2733
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg0, neg8, neg1] using c632
  have unit242 : ¬ (z 242 = true) := by
    simpa [neg0, neg6, neg8] using c687
  have unit186 : (z 186 = true) := by
    simpa [unit184, neg1] using c3024
  have unit126 : (z 126 = true) := by
    simpa [unit184, neg1, neg2] using c579
  have unit244 : (z 244 = true) := by
    simpa [neg6, unit242] using c733
  have unit127 : (z 127 = true) := by
    simpa [unit126, neg1, unit125] using c574
  have unit124 : (z 124 = true) := by
    simpa [unit125, neg2, unit126] using c523
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit124, unit127, unit244, unit126, unit186, neg0, unit125, neg3, neg4, neg5, neg6, unit119, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22] using c3242
  have unit121 : (z 121 = true) := by
    simpa [neg3, unit123] using c367
  have unit67 : (z 67 = true) := by
    simpa [unit123, unit124, unit125] using c470
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit121] using c268
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg7, unit119, unit121] using c272
  have unit64 : (z 64 = true) := by
    simpa [neg3, unit121, unit120] using c321
  have unit118 : (z 118 = true) := by
    simpa [unit119, neg19, unit120] using c223
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit63, unit64] using c260
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit121] using c315
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg21, unit119] using c173
  have unit61 : (z 61 = true) := by
    simpa [unit62, unit63] using c209
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c360
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg18, unit118] using c123
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit62, unit61, unit118] using c166
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit124] using c465
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg17, unit117] using c71
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit60, unit61] using c110
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c510
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg15, unit116] using c19
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit60] using c57
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c559
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit127] using c615
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg16, unit115] using c2823
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit59, unit58, unit115] using c12
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit184, unit70, unit126] using c622
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c660
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg13, unit171] using c2773
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg14, unit170, neg16] using c2780
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit114, unit58] using c2810
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c709
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg12, unit169, neg13] using c2730
  have unit112 : (z 112 = true) := by
    simpa [unit113, unit114] using c2759
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit129, neg0, unit186] using c728
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit130] using c765
  have unit131 : (z 131 = true) := by
    simpa [unit187, unit129, unit73] using c769
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, neg12, unit282] using c2687
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit113, unit112, unit169] using c2716
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit226, unit112, unit170] using c2722
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, unit186] using c776
  have unit189 : (z 189 = true) := by
    simpa [unit187, unit186] using c3059
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, neg6, unit244] using c786
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c810
  have unit132 : (z 132 = true) := by
    simpa [unit74, unit131, unit130] using c821
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg11, unit224, unit282] using c2638
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit111, unit112] using c2660
  have unit109 : (z 109 = true) := by
    simpa [unit111, unit112] using c2968
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit245, unit244] using c834
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c859
  have unit133 : (z 133 = true) := by
    simpa [unit75, unit132, unit131] using c871
  have unit190 : (z 190 = true) := by
    simpa [unit246, unit188, unit132] using c877
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, neg11, neg10] using c2595
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, unit225, unit224] using c2629
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, neg4, unit303] using c894
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit133] using c915
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit190, unit132] using c924
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit248 : (z 248 = true) := by
    simpa [unit304, unit246, unit190] using c935
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg22, unit279, neg10] using c2546
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit165 : (z 165 = true) := by
    simpa [unit223, unit167, unit109] using c2569
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit110, unit109, unit166] using c2566
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg20, unit247, unit303] using c946
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c960
  have unit135 : (z 135 = true) := by
    simpa [unit77, unit134, unit133] using c971
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit248, unit190] using c982
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, unit280, unit279] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit164 : (z 164 = true) := by
    simpa [unit108, unit165, unit166] using c2520
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit108, unit109] using c2510
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit79 : (z 79 = true) := by
    simpa [unit78, unit77] using c1009
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit192, unit134] using c1024
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit193, unit79, unit135] using c1072
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit221, unit165] using c2473
  have unit220 : (z 220 = true) := by
    simpa [unit278, unit222, unit164] using c2477
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit108] using c2459
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit250, unit136, unit192] using c1080
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit78, unit79, unit136] using c1065
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg22, unit276, unit334] using c2396
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit163, unit221] using c2430
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit220, unit164] using c2423
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit107, unit106, unit163] using c2416
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit80, unit79] using c1110
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit138, unit194, unit195] using c1178
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit160 : (z 160 = true) := by
    simpa [unit166, unit162, unit165, unit164, unit163, unit167, unit222] using c2898
  have unit161 : (z 161 = true) := by
    simpa [unit105, unit162, unit163] using c2370
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit105, unit106] using c2360
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit82 : (z 82 = true) := by
    simpa [unit81, unit80] using c1159
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit216 : (z 216 = true) := by
    simpa [unit274, unit218, unit160] using c2277
  have unit159 : (z 159 = true) := by
    simpa [unit160, unit217, unit161] using c2273
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit105] using c2309
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit81, unit82, unit139] using c1215
  have unit140 : (z 140 = true) := by
    simpa [unit196, unit138, unit82] using c1219
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit83, unit82] using c1260
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit197, unit253, unit254] using c1286
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit216, unit160] using c2223
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit104, unit103, unit160] using c2266
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit102, unit103] using c2210
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit310, unit309] using c1242
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit141 : (z 141 = true) := by
    simpa [unit83, unit140, unit139] using c1271
  have unit142 : (z 142 = true) := by
    simpa [unit84, unit141, unit140] using c1321
  have unit85 : (z 85 = true) := by
    simpa [unit84, unit83] using c1309
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg22, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit330, unit274, unit216] using c2235
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit215, unit159] using c2173
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2159
  have unit199 : (z 199 = true) := by
    simpa [unit255, unit197, unit141] using c1327
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit199, unit141] using c1374
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit256, unit142, unit198] using c1380
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit84, unit85, unit142] using c1365
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit156 : (z 156 = true) := by
    simpa [unit157, unit214, unit158] using c2123
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, unit157] using c2116
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2060
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c1475
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit144 : (z 144 = true) := by
    simpa [unit86, unit143, unit142] using c1421
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit86, unit85] using c1410
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit271, unit157, unit215] using c2130
  have unit155 : (z 155 = true) := by
    simpa [unit99, unit156, unit157] using c2070
  have unit97 : (z 97 = true) := by
    simpa [unit98, unit99] using c2009
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit145 : (z 145 = true) := by
    simpa [unit87, unit144, unit143] using c1471
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit270, unit156, unit214] using c2080
  have unit154 : (z 154 = true) := by
    simpa [unit98, unit155, unit156] using c2020
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit154] using c1966
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit201, unit145] using c1527
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit202, unit144] using c1524
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit210 : (z 210 = true) := by
    simpa [unit268, unit212, unit154] using c1977
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c1910
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit203, unit145] using c1574
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit210, unit154] using c1923
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit267, unit153, unit211] using c1930
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c1859
  have unit148 : (z 148 = true) := by
    simpa [unit147, unit204, unit146] using c1624
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit151 : (z 151 = true) := by
    simpa [unit95, unit152, unit153] using c1870
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit205, unit147] using c1674
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit151] using c1768
  simpa [unit208, unit94, unit150, unit152] using c1822

theorem derive57_3244 (z : ℕ → Bool)
    (c528 : (z 125 = true) ∨ (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 183 = true))
    (c3243 : (z 185 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c626 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c580 : (z 240 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c524 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 124 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    : ¬ (z 183 = true) ∨ ¬ (z 182 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22⟩
  have unit125 : (z 125 = true) := by
    simpa [neg8, neg1, neg0] using c528
  have unit185 : (z 185 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22] using c3243
  have unit184 : (z 184 = true) := by
    simpa [neg0, unit185] using c626
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg9, neg1, unit184] using c580
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit126, unit125, neg1] using c524
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit124, unit125] using c468
  simpa [unit123, neg2, unit124] using c417

theorem derive57_3245 (z : ℕ → Bool)
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    (c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c272 : (z 177 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    : (z 123 = true) ∨ (z 125 = true) ∨ (z 122 = true) ∨ ¬ (z 119 = true) ∨ (z 177 = true) ∨ (z 181 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit121 : (z 121 = true) := by
    simpa [neg2, neg0] using c367
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg5, neg0, neg1] using c469
  have unit120 : (z 120 = true) := by
    simpa [neg3, unit121] using c268
  have unit63 : ¬ (z 63 = true) := by
    simpa [neg4, neg3, unit121] using c272
  have unit64 : (z 64 = true) := by
    simpa [neg2, unit121, unit120] using c321
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit121] using c315
  simpa [unit65, unit64, unit67] using c3177

theorem derive57_3246 (z : ℕ → Bool)
    (c1122 : (z 194 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1070 : (z 79 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1010 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 79 = true))
    (c1066 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) ∨ (z 135 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit80 : ¬ (z 80 = true) := by
    simpa [neg1, neg2, neg0] using c1122
  have unit137 : (z 137 = true) := by
    simpa [neg2, neg0] using c1118
  have unit79 : (z 79 = true) := by
    simpa [neg3, neg2, unit137] using c1070
  have unit78 : (z 78 = true) := by
    simpa [neg4, unit79] using c1010
  simpa [unit80, unit79, neg2, unit78] using c1066

theorem derive57_3253 (z : ℕ → Bool)
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1382 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 198 = true))
    (c1386 : (z 199 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true) ∨ (z 255 = true) ∨ ¬ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg1, neg2, neg0] using c1438
  have unit257 : (z 257 = true) := by
    simpa [neg2, neg0] using c1434
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, neg2, neg4] using c1382
  simpa [unit199, neg3, neg2, unit257] using c1386

theorem derive57_3255 (z : ℕ → Bool)
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2430 : (z 277 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2473 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 165 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    : ¬ (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 166 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit220 : (z 220 = true) := by
    simpa [neg0, neg2] using c2426
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg1, neg0, neg2] using c2430
  have unit164 : (z 164 = true) := by
    simpa [neg3, neg2, unit220] using c2479
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit163, unit164, neg2] using c2473
  simpa [unit165, unit164, neg4] using c2518

theorem derive57_3256 (z : ℕ → Bool)
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2522 : (z 222 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2571 : (z 109 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true))
    (c2565 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 110 = true))
    (c2610 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    : ¬ (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 166 = true) ∨ (z 167 = true) ∨ ¬ (z 111 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit165 : (z 165 = true) := by
    simpa [neg0, neg2] using c2518
  have unit108 : ¬ (z 108 = true) := by
    simpa [neg1, neg0, neg2] using c2522
  have unit109 : (z 109 = true) := by
    simpa [neg3, neg2, unit165] using c2571
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, neg2] using c2565
  simpa [unit110, unit109, neg4] using c2610

theorem derive57_3257 (z : ℕ → Bool)
    (c1069 : (z 193 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 79 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1272 : (z 197 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1220 : (z 82 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c1216 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 81 = true))
    (c1160 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1109 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    : (z 137 = true) ∨ ¬ (z 141 = true) ∨ (z 197 = true) ∨ (z 138 = true) ∨ (z 193 = true) ∨ (z 135 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit79 : ¬ (z 79 = true) := by
    simpa [neg4, neg5, neg0] using c1069
  have unit139 : (z 139 = true) := by
    simpa [neg3, neg0] using c1167
  have unit83 : ¬ (z 83 = true) := by
    simpa [neg2, unit139, neg1] using c1272
  have unit140 : (z 140 = true) := by
    simpa [unit139, neg1] using c1268
  have unit82 : (z 82 = true) := by
    simpa [neg3, unit139, unit140] using c1220
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit83, unit82, unit139] using c1216
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit81, unit82] using c1160
  simpa [unit80, unit79, unit81] using c1109

theorem derive57_3264 (z : ℕ → Bool)
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2186 : (z 215 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 273 = true))
    (c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2232 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2280 : (z 274 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2329 : (z 161 = true) ∨ (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 217 = true))
    (c2323 : (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 162 = true))
    : (z 271 = true) ∨ ¬ (z 162 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 219 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit272 : (z 272 = true) := by
    simpa [neg0, neg2] using c2133
  have unit215 : (z 215 = true) := by
    simpa [neg0, unit272, neg4] using c2186
  have unit216 : (z 216 = true) := by
    simpa [neg5, neg4, unit272] using c2237
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg4, unit215] using c2232
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg5, unit216, neg3] using c2280
  have unit161 : (z 161 = true) := by
    simpa [neg6, neg3, unit217] using c2329
  simpa [unit160, unit161, neg3, neg1] using c2323

theorem derive57_3265 (z : ℕ → Bool)
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    : ¬ (z 271 = true) ∨ (z 270 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg1, neg0, neg2] using c2139
  simpa [unit272, neg0, neg3] using c2184

theorem derive57_3266 (z : ℕ → Bool)
    (c3265 : ¬ (z 271 = true) ∨ (z 270 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c3264 : (z 271 = true) ∨ ¬ (z 162 = true) ∨ (z 270 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 219 = true))
    (c2237 : (z 216 = true) ∨ (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 272 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c2976 : ¬ (z 216 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 274 = true))
    : (z 270 = true) ∨ ¬ (z 218 = true) ∨ (z 164 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 219 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg0, neg3, neg4] using c3265
  have unit272 : (z 272 = true) := by
    simpa [unit271, neg0] using c2133
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit271, neg0, neg1, neg4, neg5, neg6] using c3264
  have unit216 : (z 216 = true) := by
    simpa [neg5, neg4, unit272] using c2237
  have unit163 : (z 163 = true) := by
    simpa [unit162, neg2] using c2417
  simpa [unit216, unit163, neg1, neg6, neg5] using c2976

theorem derive57_3267 (z : ℕ → Bool)
    (c2866 : ¬ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true) ∨ (z 274 = true) ∨ (z 329 = true) ∨ (z 277 = true) ∨ (z 333 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    : ¬ (z 272 = true) ∨ ¬ (z 270 = true) ∨ (z 329 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 333 = true) ∨ (z 277 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg3, neg0, neg4, neg2, neg6, neg5] using c2866
  simpa [unit271, neg1, neg0] using c2134

theorem derive57_3268 (z : ℕ → Bool)
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit316 : ¬ (z 316 = true) := by
    simpa [neg1, neg2, neg0] using c1494
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, neg0] using c1542
  simpa [unit317, unit316, neg3] using c1591

theorem derive57_3269 (z : ℕ → Bool)
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    (c770 : (z 73 = true) ∨ (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 131 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c710 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 73 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c866 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 74 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true))
    (c922 : (z 190 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c3246 : ¬ (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 136 = true) ∨ (z 135 = true) ∨ ¬ (z 77 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3253 : ¬ (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true) ∨ (z 255 = true) ∨ ¬ (z 198 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    : ¬ (z 189 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 130 = true) ∨ (z 129 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 318 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit131 : (z 131 = true) := by
    simpa [neg9, neg8, neg0] using c828
  have unit132 : (z 132 = true) := by
    simpa [unit131, neg8, neg2] using c824
  have unit73 : (z 73 = true) := by
    simpa [neg3, neg2, unit131] using c770
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg7, unit132, neg8] using c880
  have unit133 : (z 133 = true) := by
    simpa [unit132, neg0, unit131] using c874
  have unit72 : (z 72 = true) := by
    simpa [neg1, unit73] using c710
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, neg0] using c926
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, neg7, neg6] using c936
  have unit74 : (z 74 = true) := by
    simpa [unit73, neg2, unit72] using c766
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, neg6] using c984
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit131, unit73] using c816
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, neg5, neg4] using c1044
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit132, unit74] using c866
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg11, unit250, neg4] using c1096
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit133, unit75] using c916
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit190, unit76, unit132] using c922
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit191, unit77, unit133] using c972
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit135, unit191, unit192] using c1028
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg11, unit253, unit309] using c1246
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit194, unit136, unit135, unit77] using c3246
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit138, unit194, unit195] using c1178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit196, unit195] using c1226
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit196, unit252, unit253] using c1236
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit254, unit253] using c1284
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit254] using c1333
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg11, unit256, unit312] using c1396
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit314, unit256, unit255, unit198] using c3253
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit258, unit314, neg10] using c3268
  simpa [unit314, unit313, unit315] using c1441

theorem derive57_3270 (z : ℕ → Bool)
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    : (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 309 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg0, neg2] using c1334
  have unit311 : (z 311 = true) := by
    simpa [neg0, neg1, neg3] using c1344
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg0] using c1283
  simpa [neg5, unit253, neg4, unit311] using c1246

theorem derive57_3271 (z : ℕ → Bool)
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : ¬ (z 253 = true) ∨ ¬ (z 198 = true) ∨ (z 252 = true) ∨ ¬ (z 254 = true) ∨ (z 311 = true) ∨ ¬ (z 255 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg4, neg0, neg5] using c1288
  have unit196 : (z 196 = true) := by
    simpa [neg2, neg0, neg3] using c1236
  simpa [unit197, unit196, neg1] using c1276

theorem derive57_3272 (z : ℕ → Bool)
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    : ¬ (z 193 = true) ∨ ¬ (z 133 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true) ∨ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit192 : (z 192 = true) := by
    simpa [neg3, neg0] using c1026
  have unit135 : ¬ (z 135 = true) := by
    simpa [neg2, neg3, neg0] using c1030
  have unit134 : (z 134 = true) := by
    simpa [neg4, neg3, unit192] using c978
  simpa [unit135, unit134, neg3, neg1] using c974

theorem derive57_3273 (z : ℕ → Bool)
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c3270 : (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 309 = true) ∨ (z 343 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c3048 : (z 195 = true) ∨ (z 193 = true) ∨ ¬ (z 196 = true))
    : ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ (z 314 = true) ∨ (z 251 = true) ∨ (z 193 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit312 : (z 312 = true) := by
    simpa [neg7, neg2, neg0] using c1393
  have unit255 : (z 255 = true) := by
    simpa [unit312, neg0, neg1, neg5, neg7] using c3270
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg8, unit255, neg1] using c1346
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit312, neg0] using c1339
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit311, unit312] using c1292
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg8, neg6, unit310] using c1193
  have unit253 : (z 253 = true) := by
    simpa [unit252, neg3] using c1183
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit311, unit253, unit255] using c1288
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit253, unit254] using c1236
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit197, unit196, unit253] using c1232
  simpa [unit195, neg4, unit196] using c3048

theorem derive57_3274 (z : ℕ → Bool)
    (c1340 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 254 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg1, neg0, neg2] using c1340
  simpa [unit254, neg3, neg0] using c1284

theorem derive57_3275 (z : ℕ → Bool)
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1236 : (z 196 = true) ∨ (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 254 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1274 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 139 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1178 : (z 138 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c977 : (z 248 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    : (z 256 = true) ∨ ¬ (z 312 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 252 = true) ∨ (z 193 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ (z 318 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg0, neg1, neg3] using c3274
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg0] using c1333
  have unit197 : (z 197 = true) := by
    simpa [unit255, unit254, neg3] using c1287
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, neg2, neg1] using c1344
  have unit257 : (z 257 = true) := by
    simpa [neg0, unit255] using c1383
  have unit196 : (z 196 = true) := by
    simpa [neg4, neg3, unit254] using c1236
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, neg1] using c1392
  have unit195 : (z 195 = true) := by
    simpa [unit196, neg3, unit197] using c1231
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : (z 258 = true) := by
    simpa [unit315, unit314, neg8] using c3268
  have unit200 : (z 200 = true) := by
    simpa [neg0, unit257, unit258] using c1436
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg0, unit198, unit200] using c1380
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit200] using c1376
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit255, unit197, unit199] using c1330
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1317
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit197] using c1274
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1218
  have unit194 : (z 194 = true) := by
    simpa [unit138, unit195, unit196] using c1178
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1167
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg5, unit194] using c1076
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit138, unit137, unit194] using c1124
  have unit134 : ¬ (z 134 = true) := by
    simpa [neg6, neg7, unit192] using c977
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit136] using c1017
  simpa [unit136, unit135, unit137] using c1068

theorem derive57_3276 (z : ℕ → Bool)
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c621 : (z 70 = true) ∨ (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 126 = true))
    (c570 : (z 69 = true) ∨ (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 127 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c3269 : ¬ (z 189 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 130 = true) ∨ (z 129 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 318 = true) ∨ (z 343 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c3272 : ¬ (z 193 = true) ∨ ¬ (z 133 = true) ∨ (z 249 = true) ∨ ¬ (z 191 = true) ∨ (z 190 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c3275 : (z 256 = true) ∨ ¬ (z 312 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 252 = true) ∨ (z 193 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ (z 318 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3273 : ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ (z 314 = true) ∨ (z 251 = true) ∨ (z 193 = true) ∨ ¬ (z 309 = true) ∨ (z 308 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c3253 : ¬ (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true) ∨ (z 255 = true) ∨ ¬ (z 198 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    : ¬ (z 127 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ (z 245 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ ¬ (z 126 = true) ∨ (z 128 = true) ∨ (z 318 = true) ∨ (z 125 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit247 : (z 247 = true) := by
    simpa [neg3, neg4] using c883
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg8, neg0] using c668
  have unit70 : (z 70 = true) := by
    simpa [neg8, neg0, neg7] using c621
  have unit69 : (z 69 = true) := by
    simpa [neg10, neg7, neg0] using c570
  have unit130 : (z 130 = true) := by
    simpa [unit129, neg8] using c717
  have unit71 : (z 71 = true) := by
    simpa [unit70, neg0, unit69] using c616
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit71, unit130, unit129, neg1, neg2, unit247, neg3, neg5, neg6, neg9, neg11] using c3269
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, neg5] using c876
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg4, neg6, unit189] using c827
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, neg3, unit247] using c936
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit191, unit247] using c988
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, neg2, neg1] using c1044
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg11, unit250, neg1] using c1096
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit133, unit249, unit191, unit190] using c3272
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [neg11, unit253, unit309] using c1246
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit256 : (z 256 = true) := by
    simpa [unit312, unit311, unit253, unit252, unit193, unit248, unit190, neg9] using c3275
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg11, unit256, unit312] using c1396
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit256, unit314, unit251, unit193, unit309, unit308, neg11, neg12] using c3273
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg12, unit311, unit313] using c1343
  have unit258 : (z 258 = true) := by
    simpa [unit315, unit314, neg9] using c3268
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit255, unit256] using c1334
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit314, unit256, unit258] using c1438
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit258, unit314, unit256, unit255] using c3253
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit310, unit252, unit254] using c1235
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit200] using c1375
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit198] using c1275
  simpa [unit198, unit197, unit199] using c1326

theorem derive57_3277 (z : ℕ → Bool)
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c3253 : ¬ (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true) ∨ (z 255 = true) ∨ ¬ (z 198 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    : (z 311 = true) ∨ ¬ (z 312 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 318 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg6, neg3, neg1] using c1396
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg2, neg3] using c1334
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg2] using c1283
  have unit309 : (z 309 = true) := by
    simpa [neg6, neg0, unit253] using c1243
  have unit310 : ¬ (z 310 = true) := by
    simpa [neg0, neg1] using c1292
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg2, neg0, neg1] using c1344
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg4, unit309, unit253] using c1189
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit310, unit252, unit254] using c1235
  have unit258 : (z 258 = true) := by
    simpa [unit315, unit314, neg5] using c3268
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit314, neg3, unit258] using c1438
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit258, unit314, neg3, neg2] using c3253
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit200] using c1375
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit198] using c1275
  simpa [unit198, unit197, unit199] using c1326

theorem derive57_3278 (z : ℕ → Bool)
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c3277 : (z 311 = true) ∨ ¬ (z 312 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 318 = true) ∨ (z 343 = true))
    (c1345 : (z 255 = true) ∨ (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 311 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1389 : (z 255 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 257 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1434 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1483 : (z 258 = true) ∨ (z 257 = true) ∨ (z 259 = true))
    : ¬ (z 312 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg6, neg2, neg0] using c1396
  have unit311 : (z 311 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg5, neg6] using c3277
  have unit313 : (z 313 = true) := by
    simpa [neg1, neg0, unit311] using c1345
  have unit315 : ¬ (z 315 = true) := by
    simpa [unit314, unit313] using c1442
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg2, unit313] using c1389
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg6, unit315, neg4] using c1543
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit257, neg2] using c1434
  simpa [unit258, unit257, unit259] using c1483

theorem derive57_3279 (z : ℕ → Bool)
    (c1492 : (z 315 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1496 : (z 345 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 314 = true) ∨ ¬ (z 316 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1539 : (z 258 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 260 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1633 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    : ¬ (z 314 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit315 : (z 315 = true) := by
    simpa [neg0, neg1] using c1492
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg4, neg0, neg1] using c1496
  have unit259 : (z 259 = true) := by
    simpa [neg2, neg1, unit315] using c1545
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit258, unit259, neg1] using c1539
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c1584
  simpa [unit261, unit260, neg3] using c1633

theorem derive57_3280 (z : ℕ → Bool)
    (c1289 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1297 : (z 310 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 312 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    : ¬ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit253 : (z 253 = true) := by
    simpa [neg1, neg0, neg2] using c1289
  have unit310 : (z 310 = true) := by
    simpa [neg0, neg7, neg3] using c1297
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit253, neg0] using c1246
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit310, neg1] using c1239
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit309, unit310] using c1192
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg4, unit252] using c1134
  have unit307 : (z 307 = true) := by
    simpa [unit308, unit309] using c1141
  simpa [unit250, unit308, unit307, neg5] using c1095

theorem derive57_3281 (z : ℕ → Bool)
    (c1390 : (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c3271 : ¬ (z 253 = true) ∨ ¬ (z 198 = true) ∨ (z 252 = true) ∨ ¬ (z 254 = true) ∨ (z 311 = true) ∨ ¬ (z 255 = true))
    (c1325 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c2909 : ¬ (z 253 = true) ∨ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 313 = true) ∨ (z 314 = true) ∨ (z 259 = true))
    (c1381 : (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 200 = true))
    (c1437 : (z 200 = true) ∨ (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 256 = true))
    : ¬ (z 253 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 313 = true) ∨ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 314 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit257 : (z 257 = true) := by
    simpa [neg7, neg3, neg6] using c1390
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg4, neg0, neg6] using c1288
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg8, neg2, neg0] using c1189
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg0, unit252, neg5, neg4, neg6] using c3271
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit197] using c1325
  have unit258 : ¬ (z 258 = true) := by
    simpa [neg0, unit198, unit197, neg3, neg9, neg1] using c2909
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit198, unit199, neg7] using c1381
  simpa [unit200, unit258, unit257, neg7] using c1437

theorem derive57_3282 (z : ℕ → Bool)
    (c3281 : ¬ (z 253 = true) ∨ (z 259 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 313 = true) ∨ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 314 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    : (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg2] using c3281
  have unit252 : (z 252 = true) := by
    simpa [neg8, unit253] using c1183
  simpa [unit253, unit252, neg5] using c1234

theorem derive57_3283 (z : ℕ → Bool)
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c3278 : ¬ (z 312 = true) ∨ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c3280 : ¬ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1241 : (z 310 = true) ∨ (z 309 = true) ∨ (z 311 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c3282 : (z 259 = true) ∨ ¬ (z 309 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ (z 311 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 256 = true) ∨ (z 251 = true))
    : ¬ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit312 : (z 312 = true) := by
    simpa [neg6, neg3, neg0] using c1393
  have unit255 : (z 255 = true) := by
    simpa [unit312, neg0, neg1, neg4, neg5, neg6] using c3278
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit312, neg0] using c1339
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit254, unit255, unit312, neg1, neg2, neg6, neg7] using c3280
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit311, unit312] using c1292
  have unit313 : (z 313 = true) := by
    simpa [neg8, unit311, unit255] using c1343
  have unit309 : (z 309 = true) := by
    simpa [unit310, unit311] using c1241
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg3, unit313] using c1442
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg6, unit315, neg4] using c1543
  simpa [unit259, unit309, neg3, unit313, unit311, unit254, unit255, neg0, neg1] using c3282

theorem derive57_3284 (z : ℕ → Bool)
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1239 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 254 = true))
    : ¬ (z 309 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit253 : (z 253 = true) := by
    simpa [neg3, neg2, neg0] using c1245
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg4, neg0, unit253] using c1189
  simpa [unit252, unit253, neg2, neg1] using c1239

theorem derive57_3285 (z : ℕ → Bool)
    (c3284 : ¬ (z 309 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    : ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3284
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit309, neg2] using c1243
  have unit252 : (z 252 = true) := by
    simpa [neg3, unit253] using c1183
  simpa [unit253, unit252, neg0] using c1234

theorem derive57_3286 (z : ℕ → Bool)
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c3285 : ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) ∨ (z 343 = true))
    (c1284 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1192 : (z 309 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 310 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1095 : (z 250 = true) ∨ (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 306 = true))
    : (z 311 = true) ∨ ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit313 : (z 313 = true) := by
    simpa [neg7, neg0, neg1] using c1343
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg2, neg5, unit313] using c1395
  have unit310 : (z 310 = true) := by
    simpa [neg0, unit312] using c1291
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit310, neg0, neg3, neg6] using c3285
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, neg1] using c1284
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit253, neg0, unit310] using c1245
  have unit252 : (z 252 = true) := by
    simpa [neg3, unit253] using c1183
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit309, unit310] using c1192
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg3, unit252] using c1134
  have unit307 : (z 307 = true) := by
    simpa [unit308, unit309] using c1141
  simpa [unit250, unit308, unit307, neg4] using c1095

theorem derive57_3287 (z : ℕ → Bool)
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c3286 : (z 311 = true) ∨ ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg0] using c1384
  have unit258 : (z 258 = true) := by
    simpa [unit257, neg1] using c1433
  have unit311 : (z 311 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg7, neg8] using c3286
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg8, neg0, unit311] using c1346
  have unit315 : (z 315 = true) := by
    simpa [neg4, unit313] using c1441
  have unit259 : (z 259 = true) := by
    simpa [neg6, neg5, unit315] using c1545
  simpa [unit257, unit258, unit315, unit259] using c1489

theorem derive57_3288 (z : ℕ → Bool)
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit252 : (z 252 = true) := by
    simpa [neg2, neg0] using c1183
  simpa [neg0, unit252, neg1] using c1234

theorem derive57_3289 (z : ℕ → Bool)
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c3283 : ¬ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true))
    (c3287 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 314 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c3285 : ¬ (z 254 = true) ∨ ¬ (z 310 = true) ∨ (z 311 = true) ∨ (z 251 = true) ∨ (z 343 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c1195 : (z 252 = true) ∨ (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1085 : (z 307 = true) ∨ (z 249 = true) ∨ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c935 : (z 304 = true) ∨ (z 246 = true) ∨ (z 248 = true) ∨ ¬ (z 190 = true))
    (c3275 : (z 256 = true) ∨ ¬ (z 312 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true) ∨ (z 252 = true) ∨ (z 193 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ (z 318 = true))
    : (z 251 = true) ∨ (z 305 = true) ∨ (z 304 = true) ∨ (z 246 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit306 : (z 306 = true) := by
    simpa [neg1, neg2] using c991
  have unit316 : (z 316 = true) := by
    simpa [neg5, neg6] using c1591
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0, unit306, neg4, neg5, neg6, neg7, neg8, neg9] using c3283
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit256, neg0, unit306, neg4, unit316, neg5, neg7, neg9] using c3287
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit256] using c1333
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg0] using c3288
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit255, unit254, unit253] using c1290
  have unit309 : (z 309 = true) := by
    simpa [neg7, unit311, unit253] using c1243
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg0, unit309, unit253] using c1189
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit254, unit311, neg0, neg7] using c3285
  have unit250 : (z 250 = true) := by
    simpa [neg0, unit252] using c1133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit252, unit310, unit309] using c1195
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit308, unit309] using c1142
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg9, neg1, unit307] using c1043
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit307, unit249, neg0] using c1085
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, unit250] using c1034
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg2, neg3, unit248] using c935
  simpa [unit256, unit312, unit311, unit253, unit252, unit193, unit248, unit190, neg6] using c3275

theorem derive57_3290 (z : ℕ → Bool)
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1139 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 252 = true))
    : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit250 : ¬ (z 250 = true) := by
    simpa [neg4, neg3, neg0] using c1096
  simpa [unit250, neg2, neg0, neg1] using c1139

theorem derive57_3291 (z : ℕ → Bool)
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 129 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit189 : (z 189 = true) := by
    simpa [neg3, neg0] using c876
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg2, neg3, neg0] using c880
  have unit131 : (z 131 = true) := by
    simpa [neg4, neg3, unit189] using c828
  have unit130 : (z 130 = true) := by
    simpa [neg1, unit131] using c768
  simpa [unit132, unit131, neg3, unit130] using c824

theorem derive57_3292 (z : ℕ → Bool)
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1287 : (z 197 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    (c3290 : ¬ (z 308 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 343 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1043 : (z 345 = true) ∨ (z 305 = true) ∨ (z 307 = true) ∨ ¬ (z 249 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1231 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 197 = true))
    : ¬ (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 255 = true) ∨ (z 311 = true) ∨ (z 248 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit252 : (z 252 = true) := by
    simpa [neg5, neg0] using c1184
  have unit309 : (z 309 = true) := by
    simpa [neg8, neg3, neg0] using c1243
  have unit197 : (z 197 = true) := by
    simpa [neg2, neg1, neg0] using c1287
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit252, neg5, neg6, neg8] using c3290
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit308, unit309] using c1142
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg9, neg7, unit307] using c1043
  have unit250 : (z 250 = true) := by
    simpa [unit249, neg4] using c1033
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit250, neg5] using c1086
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit308, unit250, unit252] using c1138
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  simpa [unit195, unit196, neg0, unit197] using c1231

theorem derive57_3293 (z : ℕ → Bool)
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1229 : (z 139 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1074 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 135 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c978 : (z 134 = true) ∨ (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 192 = true))
    : ¬ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) ∨ (z 197 = true) ∨ (z 252 = true) ∨ ¬ (z 193 = true) ∨ (z 190 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg5, neg3, neg0] using c1180
  have unit139 : (z 139 = true) := by
    simpa [neg4, neg0, neg1] using c1229
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1168
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1117
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, neg6] using c1074
  have unit191 : (z 191 = true) := by
    simpa [unit135, neg2, neg6] using c1028
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1018
  simpa [unit134, neg7, unit191, neg2] using c978

theorem derive57_3294 (z : ℕ → Bool)
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1333 : (z 255 = true) ∨ (z 254 = true) ∨ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c3292 : ¬ (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 255 = true) ∨ (z 311 = true) ∨ (z 248 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1234 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c1285 : (z 311 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 197 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c3293 : ¬ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true) ∨ (z 197 = true) ∨ (z 252 = true) ∨ ¬ (z 193 = true) ∨ (z 190 = true))
    (c1275 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1328 : (z 141 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c1324 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 140 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1174 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 137 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    : (z 255 = true) ∨ (z 256 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg3, neg8, neg7] using c1044
  have unit250 : (z 250 = true) := by
    simpa [neg3, neg4] using c1033
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg13, unit250, neg7] using c1096
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit193 : (z 193 = true) := by
    simpa [neg3, unit250, neg6] using c1086
  have unit254 : (z 254 = true) := by
    simpa [neg0, neg1] using c1333
  have unit257 : (z 257 = true) := by
    simpa [neg1, neg0] using c1383
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit254, neg0, neg2, neg4, neg6, neg7, neg8, neg13, neg14] using c3292
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit254] using c1234
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg2, unit253, neg0] using c1285
  have unit194 : (z 194 = true) := by
    simpa [unit252, neg6, unit250] using c1137
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit250, unit194] using c1081
  have unit195 : (z 195 = true) := by
    simpa [unit194, neg6, unit193] using c1132
  have unit312 : (z 312 = true) := by
    simpa [neg2, unit310] using c1291
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg1, neg11, unit312] using c1395
  have unit315 : (z 315 = true) := by
    simpa [neg11, unit313] using c1441
  have unit258 : (z 258 = true) := by
    simpa [unit315, neg11, neg12] using c3268
  have unit200 : (z 200 = true) := by
    simpa [neg1, unit257, unit258] using c1436
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit192, unit194, unit197, unit252, unit193, neg5] using c3293
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit196] using c1275
  have unit138 : (z 138 = true) := by
    simpa [unit196, unit195, unit194] using c1179
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg1, unit198, unit200] using c1380
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit200] using c1376
  have unit141 : (z 141 = true) := by
    simpa [unit197, unit198, unit199] using c1328
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit142, unit141, unit198] using c1324
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1268
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit139, unit138, unit195] using c1174
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit137, unit138] using c1118
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit137] using c1067
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit136, unit135, unit192] using c1024
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg3, unit135, unit193] using c1030
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c968
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit134] using c917
  have unit189 : (z 189 = true) := by
    simpa [neg5, unit191] using c925
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit133, unit132, unit189] using c874
  simpa [unit131, neg10, neg9, unit189] using c828

theorem derive57_3295 (z : ℕ → Bool)
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c3294 : (z 255 = true) ∨ (z 256 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1343 : (z 345 = true) ∨ (z 311 = true) ∨ (z 313 = true) ∨ ¬ (z 255 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1395 : (z 256 = true) ∨ (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 312 = true))
    (c1543 : (z 343 = true) ∨ (z 315 = true) ∨ (z 317 = true) ∨ ¬ (z 259 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2909 : ¬ (z 253 = true) ∨ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 313 = true) ∨ (z 314 = true) ∨ (z 259 = true))
    (c1126 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1175 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c1276 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    : (z 256 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, neg7, neg6] using c1044
  have unit250 : (z 250 = true) := by
    simpa [neg2, neg3] using c1033
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg13, unit250, neg6] using c1096
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit193 : (z 193 = true) := by
    simpa [neg2, unit250, neg5] using c1086
  have unit255 : (z 255 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg12, neg13, neg14] using c3294
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, unit255] using c1384
  have unit313 : (z 313 = true) := by
    simpa [neg14, neg1, unit255] using c1343
  have unit258 : (z 258 = true) := by
    simpa [unit257, neg0] using c1433
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg10, unit313] using c1442
  have unit312 : ¬ (z 312 = true) := by
    simpa [neg0, neg10, unit313] using c1395
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg13, unit315, neg11] using c1543
  have unit310 : (z 310 = true) := by
    simpa [neg1, unit312] using c1291
  have unit253 : (z 253 = true) := by
    simpa [neg1, unit310, unit309] using c1245
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit309, unit310] using c1194
  have unit197 : ¬ (z 197 = true) := by
    simpa [neg1, unit253, unit255] using c1288
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit308, unit250, unit252] using c1138
  have unit198 : (z 198 = true) := by
    simpa [unit253, unit197, unit258, unit313, neg10, unit259] using c2909
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c1126
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit194] using c1175
  simpa [unit197, unit196, unit198] using c1276

theorem derive57_3296 (z : ℕ → Bool)
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c3295 : (z 256 = true) ∨ (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1393 : (z 343 = true) ∨ (z 312 = true) ∨ (z 314 = true) ∨ ¬ (z 256 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c1233 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c1132 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 193 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1286 : (z 197 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c1230 : (z 253 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1226 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c1180 : (z 252 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1124 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 136 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c974 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 133 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c827 : (z 245 = true) ∨ (z 187 = true) ∨ (z 189 = true) ∨ ¬ (z 131 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    : (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 245 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit250 : (z 250 = true) := by
    simpa [neg1, neg2] using c1033
  have unit193 : (z 193 = true) := by
    simpa [neg1, unit250, neg4] using c1086
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg13, unit250, neg5] using c1096
  have unit256 : (z 256 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg8, neg9, neg10, neg11, neg12, neg13, neg14] using c3295
  have unit312 : (z 312 = true) := by
    simpa [neg13, neg10, unit256] using c1393
  have unit310 : ¬ (z 310 = true) := by
    simpa [neg0, unit312] using c1292
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg14, unit308, unit310] using c1193
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, neg4] using c1184
  have unit194 : (z 194 = true) := by
    simpa [unit252, neg4, unit250] using c1137
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit252] using c1233
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit250, unit194] using c1081
  have unit195 : (z 195 = true) := by
    simpa [unit194, neg4, unit193] using c1132
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit256] using c1334
  have unit197 : (z 197 = true) := by
    simpa [unit253, unit254, unit255] using c1286
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit253, unit195, unit197] using c1230
  have unit196 : (z 196 = true) := by
    simpa [unit195, unit197] using c1226
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit252, unit194, unit196] using c1180
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1167
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit138, unit137, unit194] using c1124
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1068
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1017
  have unit191 : (z 191 = true) := by
    simpa [unit135, unit192, unit193] using c1028
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit135, unit134, unit191] using c974
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg3, unit191] using c926
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit133, unit134] using c918
  have unit131 : ¬ (z 131 = true) := by
    simpa [neg7, neg9, unit189] using c827
  simpa [unit132, unit131, unit133] using c867

theorem derive57_3297 (z : ℕ → Bool)
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c3053 : (z 124 = true) ∨ ¬ (z 128 = true) ∨ (z 177 = true) ∨ (z 184 = true) ∨ (z 180 = true) ∨ (z 183 = true) ∨ (z 239 = true) ∨ (z 236 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 174 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c838 : (z 302 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3276 : ¬ (z 127 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ (z 245 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ ¬ (z 126 = true) ∨ (z 128 = true) ∨ (z 318 = true) ∨ (z 125 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c3289 : (z 251 = true) ∨ (z 305 = true) ∨ (z 304 = true) ∨ (z 246 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true))
    (c3291 : ¬ (z 190 = true) ∨ ¬ (z 129 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c3296 : (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 245 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1246 : (z 343 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    : (z 124 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ (z 125 = true) ∨ (z 184 = true) ∨ (z 183 = true) ∨ (z 180 = true) ∨ ¬ (z 303 = true) ∨ (z 302 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ (z 239 = true) ∨ ¬ (z 174 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit185 : (z 185 = true) := by
    simpa [neg6, neg7] using c625
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg0, neg12, neg6, neg8, neg7, neg13, neg15, neg18, neg14] using c3053
  have unit126 : (z 126 = true) := by
    simpa [neg5, neg0] using c517
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit128, neg6, unit185] using c678
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, neg11, neg4] using c786
  have unit246 : ¬ (z 246 = true) := by
    simpa [neg10, unit188, neg4] using c838
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit245] using c883
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit246, neg10, neg9] using c894
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg16, unit247, neg9] using c946
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit306, unit305, unit246, unit245, unit188, unit187, unit126, unit128, neg3, neg5, neg16, neg19] using c3276
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit251 : (z 251 = true) := by
    simpa [unit305, unit304, unit246, neg1, neg2, neg3, neg16, neg17, neg19] using c3289
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit129, unit246, unit188, unit187] using c3291
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit190, unit246, unit247] using c936
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg16, unit250, unit306] using c1096
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit311 : (z 311 = true) := by
    simpa [unit249, unit248, unit190, unit251, unit306, unit305, unit245, unit188, unit187, neg1, neg2, neg3, neg16, neg19] using c3296
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg16, unit309, unit311] using c1246
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit311] using c1242
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit253, unit309, unit251] using c1190
  simpa [unit252, unit308, unit309, unit310] using c1194

theorem derive57_3298 (z : ℕ → Bool)
    (c1242 : (z 310 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 311 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit310 : (z 310 = true) := by
    simpa [neg0, neg1] using c1242
  simpa [neg3, neg2, neg0, unit310] using c1194

theorem derive57_3299 (z : ℕ → Bool)
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1244 : (z 253 = true) ∨ (z 309 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 311 = true))
    : ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true) ∨ (z 253 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg0, neg1, neg2] using c3298
  have unit310 : (z 310 = true) := by
    simpa [unit309, neg1] using c1191
  simpa [neg3, unit309, unit310, neg0] using c1244

theorem derive57_3300 (z : ℕ → Bool)
    (c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c2922 : (z 247 = true) ∨ ¬ (z 248 = true) ∨ (z 245 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c837 : (z 188 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    : ¬ (z 249 = true) ∨ ¬ (z 250 = true) ∨ (z 190 = true) ∨ ¬ (z 306 = true) ∨ (z 246 = true) ∨ ¬ (z 244 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit248 : (z 248 = true) := by
    simpa [neg0, neg3, neg1] using c1039
  have unit247 : ¬ (z 247 = true) := by
    simpa [neg2, neg4, unit248] using c936
  have unit245 : (z 245 = true) := by
    simpa [unit247, unit248] using c2922
  have unit191 : (z 191 = true) := by
    simpa [unit247, unit248, neg0] using c986
  have unit187 : (z 187 = true) := by
    simpa [neg6, neg5, unit245] using c786
  have unit188 : (z 188 = true) := by
    simpa [neg4, unit245, neg5] using c837
  have unit189 : ¬ (z 189 = true) := by
    simpa [neg2, unit191] using c926
  simpa [unit189, unit188, unit245, unit187] using c832

theorem derive57_3301 (z : ℕ → Bool)
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1137 : (z 194 = true) ∨ (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 250 = true))
    (c3299 : ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true) ∨ (z 253 = true))
    (c3300 : ¬ (z 249 = true) ∨ ¬ (z 250 = true) ∨ (z 190 = true) ∨ ¬ (z 306 = true) ∨ (z 246 = true) ∨ ¬ (z 244 = true) ∨ (z 243 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1081 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 194 = true))
    (c933 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c884 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 247 = true))
    (c785 : (z 301 = true) ∨ (z 243 = true) ∨ (z 245 = true) ∨ ¬ (z 187 = true))
    (c3296 : (z 311 = true) ∨ (z 249 = true) ∨ (z 248 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 245 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c877 : (z 246 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 132 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c666 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 70 = true))
    (c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true))
    (c766 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 72 = true))
    (c772 : (z 187 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c972 : (z 191 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c920 : (z 76 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true))
    (c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true))
    (c860 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 250 = true) ∨ (z 252 = true) ∨ (z 253 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg19, neg0, neg5] using c1096
  have unit194 : (z 194 = true) := by
    simpa [neg1, neg4, neg0] using c1137
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit308, neg1, neg2] using c3299
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg0, neg3, neg5, neg7, neg14, neg18] using c3300
  have unit193 : (z 193 = true) := by
    simpa [unit249, neg0, neg4] using c1086
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit249, neg0] using c1034
  have unit192 : (z 192 = true) := by
    simpa [unit193, neg0, unit194] using c1081
  have unit247 : (z 247 = true) := by
    simpa [neg7, unit248] using c933
  have unit245 : ¬ (z 245 = true) := by
    simpa [neg7, unit247] using c884
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg17, neg18, unit245] using c785
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit311, unit249, unit248, neg3, neg4, neg5, neg6, unit245, unit187, neg11, neg12, neg13, neg19, neg20] using c3296
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit187] using c825
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c775
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg7, unit188, neg3] using c877
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg3, unit189] using c926
  have unit128 : (z 128 = true) := by
    simpa [neg16, neg15, unit186] using c678
  have unit129 : (z 129 = true) := by
    simpa [unit187, unit186, neg15] using c729
  have unit135 : (z 135 = true) := by
    simpa [unit191, unit192, unit193] using c1028
  have unit70 : (z 70 = true) := by
    simpa [neg10, neg9, unit128] using c620
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit186, unit128] using c724
  have unit69 : (z 69 = true) := by
    simpa [neg8, unit70] using c560
  have unit71 : (z 71 = true) := by
    simpa [unit70, neg9, unit69] using c616
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit128, unit70] using c666
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit129, unit71] using c716
  have unit74 : (z 74 = true) := by
    simpa [unit73, unit130, unit72] using c766
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit187, unit73, unit129] using c772
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit135] using c968
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit191, unit133, unit135] using c972
  have unit76 : (z 76 = true) := by
    simpa [unit132, unit133, unit134] using c920
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit77, unit76, unit133] using c916
  simpa [unit75, unit74, unit76] using c860

theorem derive57_3302 (z : ℕ → Bool)
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c730 : (z 243 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c674 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 127 = true))
    : ¬ (z 187 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 243 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit186 : (z 186 = true) := by
    simpa [neg2, neg0] using c726
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg4, neg2, neg0] using c730
  have unit128 : (z 128 = true) := by
    simpa [neg3, neg2, unit186] using c678
  simpa [unit129, unit128, neg2, neg1] using c674

theorem derive57_3303 (z : ℕ → Bool)
    (c3302 : ¬ (z 187 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 243 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c3301 : ¬ (z 250 = true) ∨ (z 252 = true) ∨ (z 253 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1190 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 251 = true))
    : (z 253 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg7, neg13, neg14, neg16] using c3302
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, neg16, neg12] using c786
  have unit247 : (z 247 = true) := by
    simpa [neg5, unit245] using c883
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg1, neg5, unit247] using c936
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg17, unit250, neg3] using c1096
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, neg4, neg3] using c1044
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit252 : (z 252 = true) := by
    simpa [unit250, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3301
  simpa [neg0, unit252, unit309, neg2] using c1190

theorem derive57_3304 (z : ℕ → Bool)
    (c3302 : ¬ (z 187 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 243 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c883 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c936 : (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 248 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1096 : (z 343 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c3303 : (z 253 = true) ∨ (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    : (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg6, neg12, neg13, neg15] using c3302
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, neg15, neg11] using c786
  have unit247 : (z 247 = true) := by
    simpa [neg4, unit245] using c883
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg4, unit247] using c936
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit193 : (z 193 = true) := by
    simpa [unit249, unit250, neg1] using c1086
  have unit308 : ¬ (z 308 = true) := by
    simpa [neg16, unit250, neg2] using c1096
  have unit253 : (z 253 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c3303
  have unit252 : (z 252 = true) := by
    simpa [neg1, unit253] using c1184
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit308, unit250, unit252] using c1138
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit194, unit193, unit250] using c1082
  have unit191 : (z 191 = true) := by
    simpa [neg0, unit192] using c975
  simpa [unit192, unit191, unit193] using c1026

theorem derive57_3305 (z : ℕ → Bool)
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c825 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    : (z 189 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit188 : ¬ (z 188 = true) := by
    simpa [neg0, neg1] using c876
  simpa [unit188, neg2, neg0] using c825

theorem derive57_3306 (z : ℕ → Bool)
    (c3305 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c678 : (z 128 = true) ∨ (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 186 = true))
    (c729 : (z 129 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c822 : (z 188 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c772 : (z 187 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c759 : (z 73 = true) ∨ (z 72 = true) ∨ (z 74 = true))
    (c716 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 71 = true))
    : (z 188 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit189 : (z 189 = true) := by
    simpa [neg1, neg2] using c3305
  have unit186 : (z 186 = true) := by
    simpa [neg2, neg0] using c775
  have unit132 : (z 132 = true) := by
    simpa [neg0, unit189, neg1] using c878
  have unit128 : (z 128 = true) := by
    simpa [neg7, neg6, unit186] using c678
  have unit129 : (z 129 = true) := by
    simpa [neg2, unit186, neg6] using c729
  have unit70 : (z 70 = true) := by
    simpa [neg5, neg4, unit128] using c620
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit186, unit128] using c724
  have unit69 : (z 69 = true) := by
    simpa [neg3, unit70] using c560
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit132] using c818
  have unit74 : ¬ (z 74 = true) := by
    simpa [neg0, unit130, unit132] using c822
  have unit71 : (z 71 = true) := by
    simpa [unit70, neg4, unit69] using c616
  have unit73 : ¬ (z 73 = true) := by
    simpa [neg2, unit129, unit131] using c772
  have unit72 : (z 72 = true) := by
    simpa [unit73, unit74] using c759
  simpa [unit73, unit72, unit129, unit71] using c716

theorem derive57_3307 (z : ℕ → Bool)
    (c3302 : ¬ (z 187 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 243 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c894 : (z 246 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3289 : (z 251 = true) ∨ (z 305 = true) ∨ (z 304 = true) ∨ (z 246 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true))
    (c3304 : (z 190 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 306 = true) ∨ (z 305 = true) ∨ (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ (z 345 = true))
    (c3305 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true))
    (c3306 : (z 188 = true) ∨ ¬ (z 190 = true) ∨ (z 187 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c880 : (z 246 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c3291 : ¬ (z 190 = true) ∨ ¬ (z 129 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true) ∨ (z 187 = true))
    (c828 : (z 131 = true) ∨ (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 189 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c824 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 130 = true))
    : (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg2, neg8, neg9, neg12] using c3302
  have unit244 : (z 244 = true) := by
    simpa [neg12, neg7] using c733
  have unit303 : (z 303 = true) := by
    simpa [neg10, neg11] using c841
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg0, neg10, unit303] using c894
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit251 : (z 251 = true) := by
    simpa [unit305, unit304, neg0, neg4, neg5, neg6, neg13, neg14, neg15] using c3289
  have unit190 : (z 190 = true) := by
    simpa [unit251, unit306, unit305, neg0, neg1, neg2, neg3, neg4, neg5, neg6, unit244, neg8, neg9, neg11, neg12, neg13, neg15] using c3304
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit187] using c3305
  have unit188 : (z 188 = true) := by
    simpa [unit190, unit187, neg1, neg2, neg3, neg8, neg9] using c3306
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c776
  have unit132 : ¬ (z 132 = true) := by
    simpa [neg0, unit188, unit190] using c880
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit190, neg0, unit188, unit187] using c3291
  have unit131 : (z 131 = true) := by
    simpa [unit187, unit188, unit189] using c828
  have unit128 : ¬ (z 128 = true) := by
    simpa [neg7, neg9, unit186] using c677
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  simpa [unit132, unit131, unit188, unit130] using c824

theorem derive57_3308 (z : ℕ → Bool)
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c733 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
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
    (c2537 : (z 222 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2396 : (z 345 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c3255 : ¬ (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 221 = true) ∨ (z 222 = true) ∨ ¬ (z 166 = true))
    (c2387 : (z 219 = true) ∨ (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 275 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2295 : (z 274 = true) ∨ (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 330 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c3256 : ¬ (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 166 = true) ∨ (z 167 = true) ∨ ¬ (z 111 = true))
    (c2479 : (z 164 = true) ∨ (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 220 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c3266 : (z 270 = true) ∨ ¬ (z 218 = true) ∨ (z 164 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 219 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c3267 : ¬ (z 272 = true) ∨ ¬ (z 270 = true) ∨ (z 329 = true) ∨ ¬ (z 273 = true) ∨ (z 274 = true) ∨ (z 333 = true) ∨ (z 277 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2235 : (z 330 = true) ∨ (z 272 = true) ∨ (z 274 = true) ∨ ¬ (z 216 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2985 : ¬ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 271 = true) ∨ (z 326 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1891 : (z 323 = true) ∨ (z 322 = true) ∨ (z 324 = true))
    (c2993 : ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ ¬ (z 270 = true) ∨ (z 216 = true) ∨ (z 219 = true) ∨ (z 275 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c2980 : (z 268 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ (z 321 = true) ∨ (z 272 = true) ∨ (z 216 = true) ∨ ¬ (z 218 = true) ∨ (z 219 = true) ∨ (z 271 = true) ∨ (z 326 = true) ∨ (z 327 = true) ∨ (z 343 = true))
    (c1695 : (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 318 = true))
    (c1642 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1591 : (z 317 = true) ∨ (z 316 = true) ∨ (z 318 = true))
    (c3279 : ¬ (z 314 = true) ∨ ¬ (z 316 = true) ∨ (z 317 = true) ∨ (z 262 = true) ∨ (z 345 = true))
    (c3297 : (z 124 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ ¬ (z 244 = true) ∨ (z 125 = true) ∨ (z 184 = true) ∨ (z 183 = true) ∨ (z 180 = true) ∨ ¬ (z 303 = true) ∨ (z 302 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ (z 239 = true) ∨ ¬ (z 174 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c471 : (z 67 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true))
    (c420 : (z 66 = true) ∨ (z 122 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 124 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c466 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 66 = true))
    (c3302 : ¬ (z 187 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 243 = true))
    (c786 : (z 187 = true) ∨ (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 245 = true))
    (c3307 : (z 246 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 127 = true) ∨ (z 126 = true) ∨ (z 314 = true) ∨ (z 317 = true) ∨ (z 318 = true) ∨ (z 242 = true) ∨ ¬ (z 185 = true) ∨ (z 184 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true))
    (c834 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    : ¬ (z 62 = true) ∨ ¬ (z 334 = true) ∨ (z 335 = true) ∨ ¬ (z 279 = true) ∨ (z 280 = true) ∨ (z 225 = true) ∨ (z 226 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 123 = true) ∨ (z 242 = true) ∨ (z 125 = true) ∨ (z 184 = true) ∨ (z 183 = true) ∨ (z 122 = true) ∨ (z 180 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ ¬ (z 119 = true) ∨ (z 177 = true) ∨ (z 239 = true) ∨ ¬ (z 174 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30⟩
  have unit224 : (z 224 = true) := by
    simpa [neg5, neg6] using c2675
  have unit117 : (z 117 = true) := by
    simpa [neg11, neg29, neg22] using c173
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg25, neg11] using c123
  have unit121 : ¬ (z 121 = true) := by
    simpa [neg17, neg12] using c368
  have unit120 : (z 120 = true) := by
    simpa [unit121, neg17] using c317
  have unit63 : (z 63 = true) := by
    simpa [unit121, unit120, neg22] using c271
  have unit244 : (z 244 = true) := by
    simpa [neg21, neg13] using c733
  have unit185 : (z 185 = true) := by
    simpa [neg15, neg16] using c625
  have unit303 : (z 303 = true) := by
    simpa [neg19, neg20] using c841
  have unit61 : (z 61 = true) := by
    simpa [neg0, neg22, unit63] using c215
  have unit60 : (z 60 = true) := by
    simpa [unit61, neg11, neg0] using c165
  have unit59 : (z 59 = true) := by
    simpa [unit60, unit117, unit61] using c115
  have unit58 : (z 58 = true) := by
    simpa [unit59, unit116, unit60] using c63
  have unit114 : (z 114 = true) := by
    simpa [unit58, neg10, unit59] using c11
  have unit113 : (z 113 = true) := by
    simpa [unit114, neg9, unit58] using c2815
  have unit112 : (z 112 = true) := by
    simpa [unit113, neg8, unit114] using c2765
  have unit111 : (z 111 = true) := by
    simpa [unit112, neg7, unit113] using c2715
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg6, unit112, neg8] using c2722
  have unit167 : ¬ (z 167 = true) := by
    simpa [neg5, unit111, neg7] using c2672
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit167, neg5, unit224] using c2629
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit222, neg4, neg3] using c2537
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, neg3] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, neg2, neg1] using c2445
  have unit332 : ¬ (z 332 = true) := by
    simpa [neg30, unit276, neg1] using c2396
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit277, unit221, unit222, unit166] using c3255
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit219, unit277, unit276] using c2387
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit330 : ¬ (z 330 = true) := by
    simpa [unit274, unit332, unit331] using c2295
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg30, unit273, unit331] using c2246
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit222, unit166, unit167, unit111] using c3256
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit164, unit222, unit221] using c2479
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit270 : (z 270 = true) := by
    simpa [unit218, unit164, unit328, unit273, unit274, unit219] using c3266
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg30, unit270, unit328] using c2096
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit270, unit329, unit273, unit274, unit333, unit277] using c3267
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit330, unit272, unit274] using c2235
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit270, unit216, unit271, unit326] using c2985
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit324] using c1891
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit323, unit268, unit270, unit216, unit219, unit275, unit271, unit327] using c2993
  have unit321 : ¬ (z 321 = true) := by
    simpa [unit265, unit323, unit322] using c1845
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit321, unit322] using c1792
  have unit319 : (z 319 = true) := by
    simpa [unit320, unit321] using c1741
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit268, unit320, unit321, unit272, unit216, unit218, unit219, unit271, unit326, unit327, neg27] using c2980
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit262, unit320, unit319] using c1695
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit318, unit319] using c1642
  have unit316 : (z 316 = true) := by
    simpa [unit317, unit318] using c1591
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit316, unit317, unit262, neg30] using c3279
  have unit124 : (z 124 = true) := by
    simpa [unit314, unit317, unit318, unit244, neg14, neg15, neg16, neg18, unit303, neg19, neg21, neg23, neg24, neg25, neg26, neg27, neg28, neg29, neg30] using c3297
  have unit126 : ¬ (z 126 = true) := by
    simpa [neg14, unit124] using c518
  have unit67 : (z 67 = true) := by
    simpa [neg14, unit124, neg12] using c471
  have unit66 : (z 66 = true) := by
    simpa [neg17, neg12, unit124] using c420
  have unit127 : (z 127 = true) := by
    simpa [unit126, neg14] using c567
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit124, unit66] using c466
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit127, unit185, neg15, neg21] using c3302
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit187, neg21, unit244] using c786
  have unit246 : (z 246 = true) := by
    simpa [unit68, unit127, unit126, unit314, unit317, unit318, neg13, unit185, neg15, neg19, neg20, neg21, neg27, neg28, neg30] using c3307
  simpa [unit245, unit244, unit246] using c834

theorem derive57_3309 (z : ℕ → Bool)
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c229 : (z 119 = true) ∨ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c744 : (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c3241 : ¬ (z 180 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c377 : (z 236 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 122 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c3244 : ¬ (z 183 = true) ∨ ¬ (z 182 = true) ∨ (z 122 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ (z 177 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true) ∨ (z 343 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c527 : (z 239 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 125 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c3245 : (z 123 = true) ∨ (z 125 = true) ∨ (z 122 = true) ∨ ¬ (z 119 = true) ∨ (z 177 = true) ∨ (z 181 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c223 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 120 = true))
    (c271 : (z 63 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    (c123 : (z 116 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 118 = true))
    (c71 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 117 = true))
    (c19 : (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 116 = true))
    (c2823 : (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 115 = true))
    (c2773 : (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 171 = true))
    (c2780 : (z 284 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2730 : (z 283 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c2687 : (z 225 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c2638 : (z 338 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2595 : (z 280 = true) ∨ (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 336 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c3308 : ¬ (z 62 = true) ∨ ¬ (z 334 = true) ∨ (z 335 = true) ∨ ¬ (z 279 = true) ∨ (z 280 = true) ∨ (z 225 = true) ∨ (z 226 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 123 = true) ∨ (z 242 = true) ∨ (z 125 = true) ∨ (z 184 = true) ∨ (z 183 = true) ∨ (z 122 = true) ∨ (z 180 = true) ∨ (z 302 = true) ∨ (z 301 = true) ∨ (z 243 = true) ∨ ¬ (z 119 = true) ∨ (z 177 = true) ∨ (z 239 = true) ∨ ¬ (z 174 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c265 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 64 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c359 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c419 : (z 180 = true) ∨ (z 122 = true) ∨ (z 124 = true) ∨ ¬ (z 66 = true))
    (c415 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 67 = true))
    (c471 : (z 67 = true) ∨ (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 123 = true))
    : (z 243 = true) ∨ (z 177 = true) ∨ (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 300 = true) ∨ (z 299 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ (z 178 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21⟩
  have unit176 : (z 176 = true) := by
    simpa [neg16, neg20] using c3240
  have unit119 : (z 119 = true) := by
    simpa [neg1, unit176, neg20] using c229
  have unit241 : (z 241 = true) := by
    simpa [neg6, neg3] using c583
  have unit282 : (z 282 = true) := by
    simpa [neg9, neg11] using c2733
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg0, neg5, neg4] using c744
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, neg4] using c792
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit302, unit301, neg0, neg1, unit241, neg2, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg20, neg21] using c3241
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg17, neg16, unit180] using c377
  have unit182 : (z 182 = true) := by
    simpa [neg2, unit180] using c475
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit122, unit302, unit301, neg0, neg1, unit241, neg2, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, unit176, neg18, neg20, neg21] using c3244
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit125 : ¬ (z 125 = true) := by
    simpa [neg3, neg2, unit183] using c527
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit184, neg6, unit241] using c636
  have unit123 : (z 123 = true) := by
    simpa [unit125, unit122, unit119, neg1, neg2] using c3245
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, unit123] using c368
  have unit120 : (z 120 = true) := by
    simpa [unit121, unit122] using c317
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit176, unit120] using c223
  have unit63 : (z 63 = true) := by
    simpa [unit121, unit120, unit119] using c271
  have unit117 : (z 117 = true) := by
    simpa [unit118, neg20, unit119] using c173
  have unit116 : (z 116 = true) := by
    simpa [unit117, neg15, unit118] using c123
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg14, unit117] using c71
  have unit171 : (z 171 = true) := by
    simpa [unit115, neg12, unit116] using c19
  have unit170 : (z 170 = true) := by
    simpa [unit171, neg13, unit115] using c2823
  have unit169 : (z 169 = true) := by
    simpa [unit170, neg10, unit171] using c2773
  have unit226 : ¬ (z 226 = true) := by
    simpa [neg11, unit170, neg13] using c2780
  have unit225 : ¬ (z 225 = true) := by
    simpa [neg9, unit169, neg10] using c2730
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit225, neg9, unit282] using c2687
  have unit280 : ¬ (z 280 = true) := by
    simpa [neg8, unit224, unit282] using c2638
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : ¬ (z 336 = true) := by
    simpa [unit280, neg8, neg7] using c2595
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg21, unit279, neg7] using c2546
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit334, unit335, unit279, unit280, unit225, unit226, unit169, unit170, unit171, unit115, unit118, unit123, unit242, unit125, unit184, unit183, unit122, unit180, unit302, unit301, neg0, unit119, neg1, neg3, neg15, neg17, neg18, neg19, neg20, neg21] using c3308
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit120] using c265
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c310
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c359
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit122, unit66] using c419
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit123] using c415
  simpa [unit67, unit125, unit124, unit123] using c471

theorem derive57_3310 (z : ℕ → Bool)
    (c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c684 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c636 : (z 184 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c632 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 183 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c525 : (z 182 = true) ∨ (z 181 = true) ∨ (z 183 = true))
    : ¬ (z 243 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 299 = true) ∨ (z 240 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg3, neg1, neg0] using c688
  have unit242 : (z 242 = true) := by
    simpa [neg1, neg0] using c684
  have unit184 : (z 184 = true) := by
    simpa [neg4, neg1, unit242] using c636
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit185, unit184, neg1] using c632
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit183, unit184] using c576
  simpa [unit182, neg2, unit183] using c525

theorem derive57_3311 (z : ℕ → Bool)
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
    (c187 : (z 175 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c3235 : ¬ (z 236 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c3239 : ¬ (z 174 = true) ∨ (z 228 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 231 = true))
    (c2838 : (z 342 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 229 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c2696 : (z 345 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 340 = true))
    (c2745 : (z 283 = true) ∨ (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 339 = true))
    (c2641 : (z 338 = true) ∨ (z 337 = true) ∨ (z 339 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c2831 : (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 172 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c444 : (z 237 = true) ∨ (z 293 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 295 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c594 : (z 240 = true) ∨ (z 296 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 298 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3238 : (z 284 = true) ∨ ¬ (z 239 = true) ∨ (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c485 : (z 295 = true) ∨ (z 237 = true) ∨ (z 239 = true) ∨ ¬ (z 181 = true))
    (c583 : (z 240 = true) ∨ (z 239 = true) ∨ (z 241 = true))
    (c3310 : ¬ (z 243 = true) ∨ ¬ (z 241 = true) ∨ (z 181 = true) ∨ (z 299 = true) ∨ (z 240 = true))
    (c3309 : (z 243 = true) ∨ (z 177 = true) ∨ (z 181 = true) ∨ (z 239 = true) ∨ ¬ (z 300 = true) ∨ (z 299 = true) ∨ (z 240 = true) ∨ ¬ (z 337 = true) ∨ (z 338 = true) ∨ (z 283 = true) ∨ ¬ (z 227 = true) ∨ (z 284 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 174 = true) ∨ (z 178 = true) ∨ (z 236 = true) ∨ (z 343 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 175 = true) ∨ (z 345 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c230 : (z 233 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c273 : (z 119 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 121 = true))
    (c427 : (z 237 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 123 = true))
    (c318 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c367 : (z 122 = true) ∨ (z 121 = true) ∨ (z 123 = true))
    : (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true) := by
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
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, neg1] using c139
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit287, unit231] using c87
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
  have unit175 : (z 175 = true) := by
    simpa [unit233, neg1, unit231] using c187
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg1, neg2] using c3235
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit292, unit234, unit236] using c335
  have unit176 : (z 176 = true) := by
    simpa [unit178, unit175] using c3240
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg1, unit176] using c181
  have unit228 : (z 228 = true) := by
    simpa [unit174, unit229, unit230, unit175, unit231] using c3239
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit342, unit228, unit229] using c2838
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit345, unit282, unit340] using c2696
  have unit339 : ¬ (z 339 = true) := by
    simpa [unit283, unit341, unit340] using c2745
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit339] using c2641
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit285, unit172] using c2831
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg2] using c342
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit237, unit293, unit294] using c444
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg0, unit296, unit297] using c594
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit284, neg0, neg1, neg2] using c3238
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit295, unit237, unit239] using c485
  have unit241 : (z 241 = true) := by
    simpa [neg0, unit239] using c583
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit241, unit181, unit299, neg0] using c3310
  have unit177 : (z 177 = true) := by
    simpa [unit243, unit181, unit239, unit300, unit299, neg0, unit337, unit338, unit283, unit227, unit284, unit172, unit228, unit173, unit174, unit178, unit236, unit343, unit344, unit175, unit345] using c3309
  have unit120 : (z 120 = true) := by
    simpa [unit178, unit177, unit176] using c279
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit233, unit175, unit177] using c230
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit119, unit120, unit177] using c273
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit237, unit179, unit181] using c427
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit121, unit120] using c318
  simpa [unit122, unit121, unit123] using c367

theorem derive57_3312 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3233 : ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c234 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c283 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c294 : (z 234 = true) ∨ (z 290 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 292 = true))
    (c94 : (z 344 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c342 : (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    (c352 : (z 292 = true) ∨ (z 345 = true) ∨ ¬ (z 343 = true) ∨ ¬ (z 344 = true))
    (c391 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c3235 : ¬ (z 236 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c335 : (z 292 = true) ∨ (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 178 = true))
    (c496 : (z 343 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c3311 : (z 240 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c486 : (z 181 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c482 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 180 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 291 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit289 : ¬ (z 289 = true) := by
    simpa [neg1] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit233 : ¬ (z 233 = true) := by
    simpa [neg1] using c3233
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit233, unit289, neg1] using c244
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit233, neg0] using c234
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, neg0] using c139
  have unit235 : (z 235 = true) := by
    simpa [unit234, unit233] using c283
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit234, unit290, neg1] using c294
  have unit344 : (z 344 = true) := by
    simpa [unit230, unit286, unit288] using c94
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit292, neg1] using c342
  have unit343 : ¬ (z 343 = true) := by
    simpa [unit292, unit345, unit344] using c352
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit292] using c391
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, neg1] using c3235
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit236, unit235] using c384
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit236] using c433
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit292, unit234, unit236] using c335
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit343, unit238, unit294] using c496
  have unit240 : (z 240 = true) := by
    simpa [neg0, neg1] using c3311
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit240] using c534
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit296, unit238, unit240] using c538
  have unit181 : (z 181 = true) := by
    simpa [unit237, unit238, unit239] using c486
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit182, unit181, unit238] using c482
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit180, unit181] using c426
  simpa [unit179, unit178, unit180] using c375

theorem derive57_3313 (z : ℕ → Bool)
    (c3228 : ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c2857 : (z 286 = true) ∨ (z 289 = true))
    (c3126 : (z 287 = true) ∨ ¬ (z 286 = true))
    (c3233 : ¬ (z 233 = true) ∨ ¬ (z 291 = true))
    (c244 : (z 233 = true) ∨ (z 289 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 291 = true))
    (c191 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c148 : (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 345 = true) ∨ ¬ (z 287 = true))
    (c145 : (z 231 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c3312 : ¬ (z 232 = true) ∨ ¬ (z 291 = true))
    (c233 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c140 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 230 = true))
    (c289 : (z 233 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 235 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c293 : (z 345 = true) ∨ (z 290 = true) ∨ (z 292 = true) ∨ ¬ (z 234 = true))
    (c82 : (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c3216 : (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 234 = true))
    (c345 : (z 235 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c29 : (z 229 = true) ∨ (z 285 = true) ∨ (z 230 = true))
    (c40 : (z 229 = true) ∨ (z 342 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 287 = true))
    (c2840 : (z 229 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 342 = true) ∨ ¬ (z 284 = true))
    (c395 : (z 236 = true) ∨ (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 292 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2846 : (z 345 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 341 = true) ∨ ¬ (z 286 = true))
    (c2784 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c2733 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c439 : (z 236 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 238 = true))
    (c492 : (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 296 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c2690 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 281 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c3018 : (z 238 = true) ∨ ¬ (z 239 = true) ∨ (z 236 = true))
    (c533 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c541 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c2634 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c2644 : (z 281 = true) ∨ (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 339 = true))
    (c589 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 241 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c2583 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c2594 : (z 280 = true) ∨ (z 336 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 338 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c645 : (z 241 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2540 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 278 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c695 : (z 242 = true) ∨ (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 298 = true))
    (c739 : (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 244 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2484 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2433 : (z 277 = true) ∨ (z 276 = true) ∨ (z 278 = true))
    (c746 : (z 345 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c2390 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 275 = true))
    (c2344 : (z 275 = true) ∨ (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 333 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c889 : (z 245 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 247 = true))
    (c2334 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2294 : (z 274 = true) ∨ (z 330 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 332 = true))
    (c934 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c945 : (z 247 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2283 : (z 274 = true) ∨ (z 273 = true) ∨ (z 275 = true))
    (c2240 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 272 = true))
    (c983 : (z 248 = true) ∨ (z 247 = true) ∨ (z 249 = true))
    (c995 : (z 248 = true) ∨ (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 304 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2184 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1039 : (z 248 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 250 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1084 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1133 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c1189 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 253 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2090 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 269 = true))
    (c3288 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ (z 251 = true))
    (c1245 : (z 253 = true) ∨ (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 309 = true))
    (c2044 : (z 269 = true) ∨ (z 325 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 327 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1283 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c1295 : (z 254 = true) ∨ (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 310 = true))
    (c1994 : (z 268 = true) ∨ (z 324 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 326 = true))
    (c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1339 : (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 256 = true))
    (c1384 : (z 256 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 257 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1940 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 266 = true))
    (c1433 : (z 257 = true) ∨ (z 256 = true) ∨ (z 258 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1884 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1489 : (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 259 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1545 : (z 259 = true) ∨ (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 315 = true))
    (c1534 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c1744 : (z 263 = true) ∨ (z 319 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 321 = true))
    (c1646 : (z 345 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 319 = true))
    (c1583 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    : ¬ (z 291 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit289 : ¬ (z 289 = true) := by
    simpa [negated] using c3228
  have unit286 : (z 286 = true) := by
    simpa [unit289] using c2857
  have unit287 : (z 287 = true) := by
    simpa [unit286] using c3126
  have unit233 : ¬ (z 233 = true) := by
    simpa [negated] using c3233
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit233, unit289, negated] using c244
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c191
  have unit345 : ¬ (z 345 = true) := by
    simpa [unit289, unit288, unit287] using c148
  have unit231 : (z 231 = true) := by
    simpa [unit289, unit288, unit287] using c145
  have unit232 : ¬ (z 232 = true) := by
    simpa [negated] using c3312
  have unit234 : (z 234 = true) := by
    simpa [unit233, unit232] using c233
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit232, unit231, unit288] using c140
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit233, unit234, negated] using c289
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit235, unit234] using c334
  have unit292 : (z 292 = true) := by
    simpa [unit345, unit290, unit234] using c293
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit230, unit231] using c82
  have unit237 : (z 237 = true) := by
    simpa [unit235, unit234] using c3216
  have unit293 : (z 293 = true) := by
    simpa [unit235, unit292, negated] using c345
  have unit285 : (z 285 = true) := by
    simpa [unit229, unit230] using c29
  have unit342 : (z 342 = true) := by
    simpa [unit229, unit286, unit287] using c40
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit229, unit285, unit342] using c2840
  have unit294 : (z 294 = true) := by
    simpa [unit236, unit293, unit292] using c395
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit345, unit237, unit293] using c446
  have unit341 : ¬ (z 341 = true) := by
    simpa [unit345, unit285, unit286] using c2846
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c2784
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c2733
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit236, unit237, unit294] using c439
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit295, unit294] using c492
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit283, unit282, unit339] using c2690
  have unit338 : (z 338 = true) := by
    simpa [unit345, unit340, unit282] using c2693
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit238, unit236] using c3018
  have unit240 : (z 240 = true) := by
    simpa [unit239, unit238] using c533
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit295] using c541
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c2634
  have unit337 : (z 337 = true) := by
    simpa [unit281, unit338, unit339] using c2644
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit239, unit240, unit297] using c589
  have unit298 : (z 298 = true) := by
    simpa [unit345, unit296, unit240] using c593
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c2583
  have unit336 : (z 336 = true) := by
    simpa [unit280, unit337, unit338] using c2594
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, unit240] using c634
  have unit299 : (z 299 = true) := by
    simpa [unit241, unit298, unit297] using c645
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit345, unit279, unit337] using c2546
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit280, unit279, unit336] using c2540
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit300 : (z 300 = true) := by
    simpa [unit242, unit299, unit298] using c695
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit242, unit243, unit300] using c739
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit278, unit279] using c2484
  have unit276 : (z 276 = true) := by
    simpa [unit277, unit278] using c2433
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit345, unit243, unit299] using c746
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit332 : (z 332 = true) := by
    simpa [unit345, unit334, unit276] using c2393
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit277, unit276, unit333] using c2390
  have unit331 : (z 331 = true) := by
    simpa [unit275, unit332, unit333] using c2344
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit304 : (z 304 = true) := by
    simpa [unit345, unit302, unit246] using c893
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit245, unit246, unit303] using c889
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit275, unit276] using c2334
  have unit330 : (z 330 = true) := by
    simpa [unit274, unit331, unit332] using c2294
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit247, unit246] using c934
  have unit305 : (z 305 = true) := by
    simpa [unit247, unit304, unit303] using c945
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit275] using c2283
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit274, unit273, unit330] using c2240
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit247] using c983
  have unit306 : (z 306 = true) := by
    simpa [unit248, unit305, unit304] using c995
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit345, unit273, unit331] using c2246
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit272, unit273] using c2184
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit345, unit249, unit305] using c1046
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit248, unit249, unit306] using c1039
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit250, unit249] using c1084
  have unit252 : (z 252 = true) := by
    simpa [unit251, unit250] using c1133
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : (z 326 = true) := by
    simpa [unit345, unit328, unit270] using c2093
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit251, unit252, unit309] using c1189
  have unit310 : (z 310 = true) := by
    simpa [unit345, unit308, unit252] using c1193
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit271, unit270, unit327] using c2090
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, unit251] using c3288
  have unit311 : (z 311 = true) := by
    simpa [unit253, unit310, unit309] using c1245
  have unit325 : (z 325 = true) := by
    simpa [unit269, unit326, unit327] using c2044
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c1283
  have unit312 : (z 312 = true) := by
    simpa [unit254, unit311, unit310] using c1295
  have unit324 : (z 324 = true) := by
    simpa [unit268, unit325, unit326] using c1994
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit345, unit267, unit325] using c1946
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit254, unit255, unit312] using c1339
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit256, unit255] using c1384
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit345, unit255, unit311] using c1346
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit268, unit267, unit324] using c1940
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit256] using c1433
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit266, unit267] using c1884
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit266] using c1833
  have unit316 : (z 316 = true) := by
    simpa [unit345, unit314, unit258] using c1493
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit257, unit258, unit315] using c1489
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit265, unit264, unit321] using c1790
  have unit320 : (z 320 = true) := by
    simpa [unit345, unit322, unit264] using c1793
  have unit317 : (z 317 = true) := by
    simpa [unit259, unit316, unit315] using c1545
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c1534
  have unit319 : (z 319 = true) := by
    simpa [unit263, unit320, unit321] using c1744
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit345, unit317, unit319] using c1646
  simpa [unit260, unit259, unit261] using c1583

theorem derive57_3314 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c433 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c384 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c435 : (z 294 = true) ∨ (z 236 = true) ∨ (z 238 = true) ∨ ¬ (z 180 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    : (z 238 = true) ∨ (z 236 = true) ∨ (z 290 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : (z 289 = true) := by
    simpa [neg2, unit291] using c241
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [neg2, unit289, unit288] using c195
  have unit292 : (z 292 = true) := by
    simpa [unit291, neg2] using c291
  have unit237 : (z 237 = true) := by
    simpa [neg1, neg0] using c433
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg1, unit237] using c384
  have unit234 : (z 234 = true) := by
    simpa [unit235, neg1] using c333
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, unit232, unit234] using c238
  have unit177 : (z 177 = true) := by
    simpa [unit234, unit235, unit289] using c3222
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit176, unit177, unit234] using c281
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c326
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit294, neg1, neg0] using c435
  simpa [unit179, unit178, unit180] using c375

theorem derive57_3315 (z : ℕ → Bool)
    (c3240 : (z 176 = true) ∨ (z 178 = true) ∨ ¬ (z 175 = true))
    (c175 : (z 175 = true) ∨ (z 174 = true) ∨ (z 176 = true))
    (c132 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 173 = true))
    (c74 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c84 : (z 173 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c32 : (z 172 = true) ∨ (z 285 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 230 = true))
    : (z 176 = true) ∨ (z 178 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit175 : ¬ (z 175 = true) := by
    simpa [neg0, neg1] using c3240
  have unit174 : (z 174 = true) := by
    simpa [unit175, neg0] using c175
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit175, unit174, neg4] using c132
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit173, unit174] using c74
  have unit229 : (z 229 = true) := by
    simpa [unit173, neg3, neg4] using c84
  simpa [unit172, neg2, unit229, neg3] using c32

theorem derive57_3316 (z : ℕ → Bool)
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c333 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg2] using c284
  simpa [unit235, neg0, neg1] using c333

theorem derive57_3317 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c3316 : (z 234 = true) ∨ (z 236 = true) ∨ ¬ (z 233 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c340 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 234 = true))
    (c3222 : ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 177 = true) ∨ ¬ (z 289 = true))
    (c3315 : (z 176 = true) ∨ (z 178 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c281 : (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 178 = true))
    : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit289 : (z 289 = true) := by
    simpa [neg2, unit291] using c241
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit232 : (z 232 = true) := by
    simpa [neg2, unit289, unit288] using c195
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit292 : (z 292 = true) := by
    simpa [unit291, neg2] using c291
  have unit234 : (z 234 = true) := by
    simpa [neg0, unit233] using c3316
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg2, unit232, unit234] using c238
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, unit292, unit234] using c340
  have unit177 : (z 177 = true) := by
    simpa [unit234, unit235, unit289] using c3222
  have unit178 : (z 178 = true) := by
    simpa [unit176, neg1, unit230, unit231] using c3315
  simpa [unit176, unit177, unit234, unit178] using c281

theorem derive57_3318 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c238 : (z 290 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c334 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c3315 : (z 176 = true) ∨ (z 178 = true) ∨ (z 285 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c288 : (z 291 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c343 : (z 343 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 235 = true))
    (c331 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 179 = true))
    (c390 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 235 = true))
    (c398 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 292 = true))
    (c446 : (z 345 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c440 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 236 = true))
    (c488 : (z 295 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    : ¬ (z 234 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : (z 344 = true) := by
    simpa [neg3, neg2] using c45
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
    simpa [neg2, unit341, unit286] using c2843
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit290, unit232, neg0] using c238
  have unit235 : (z 235 = true) := by
    simpa [neg0, unit236] using c334
  have unit178 : (z 178 = true) := by
    simpa [unit176, unit285, unit230, unit231] using c3315
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit291, unit233, unit235] using c288
  have unit293 : (z 293 = true) := by
    simpa [neg3, unit291, unit235] using c343
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit177, unit178, unit235] using c331
  have unit237 : (z 237 = true) := by
    simpa [unit236, unit293, unit235] using c390
  have unit294 : (z 294 = true) := by
    simpa [unit293, unit344, unit292] using c398
  have unit295 : ¬ (z 295 = true) := by
    simpa [neg2, unit237, unit293] using c446
  have unit181 : (z 181 = true) := by
    simpa [unit179, unit178] using c3218
  have unit238 : (z 238 = true) := by
    simpa [unit237, unit294, unit236] using c440
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit295, unit181, unit237] using c488
  simpa [unit239, unit238, neg1] using c534

theorem derive57_3319 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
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
    (c3318 : ¬ (z 234 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c3146 : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c3136 : ¬ (z 237 = true) ∨ (z 238 = true) ∨ (z 235 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 171 = true))
    (c330 : (z 235 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c432 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 179 = true))
    (c317 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c267 : (z 120 = true) ∨ (z 119 = true) ∨ (z 121 = true))
    (c373 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 123 = true))
    (c224 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 118 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c168 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c479 : (z 124 = true) ∨ (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 180 = true))
    (c467 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c523 : (z 124 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 126 = true))
    (c3003 : ¬ (z 125 = true) ∨ (z 124 = true) ∨ (z 128 = true) ∨ ¬ (z 182 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c530 : (z 239 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c568 : (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c72 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 115 = true))
    (c586 : (z 183 = true) ∨ (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 241 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2817 : (z 171 = true) ∨ (z 170 = true) ∨ (z 115 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c2828 : (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 172 = true))
    (c2774 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 169 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c677 : (z 242 = true) ∨ (z 184 = true) ∨ (z 186 = true) ∨ ¬ (z 128 = true))
    (c673 : (z 127 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 129 = true))
    (c2785 : (z 341 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2781 : (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 228 = true))
    (c2728 : (z 169 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2718 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c2667 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c718 : (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 130 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2624 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 166 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c767 : (z 130 = true) ∨ (z 129 = true) ∨ (z 131 = true))
    (c2684 : (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2517 : (z 165 = true) ∨ (z 164 = true) ∨ (z 166 = true))
    (c832 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 187 = true))
    (c848 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 301 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c823 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 132 = true))
    (c868 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c2633 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c2630 : (z 281 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c917 : (z 133 = true) ∨ (z 132 = true) ∨ (z 134 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c2593 : (z 343 = true) ∨ (z 336 = true) ∨ (z 338 = true) ∨ ¬ (z 280 = true))
    (c2587 : (z 223 = true) ∨ (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 279 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c980 : (z 248 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c973 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 135 = true))
    (c2545 : (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 335 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1018 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2477 : (z 278 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2474 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 163 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1067 : (z 136 = true) ∨ (z 135 = true) ∨ (z 137 = true))
    (c2441 : (z 334 = true) ∨ (z 333 = true) ∨ (z 335 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2418 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1138 : (z 308 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1123 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 138 = true))
    (c1168 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1127 : (z 251 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 137 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2381 : (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 220 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1217 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2347 : (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 333 = true))
    (c2324 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 160 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1273 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 141 = true))
    (c1318 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1329 : (z 141 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c1367 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1379 : (z 142 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c1423 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 144 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2180 : (z 272 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2174 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 157 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1435 : (z 314 = true) ∨ (z 256 = true) ∨ (z 258 = true) ∨ ¬ (z 200 = true))
    (c1432 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 199 = true))
    (c1468 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c1517 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c1479 : (z 144 = true) ∨ (z 202 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 200 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c1490 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 257 = true))
    (c1493 : (z 345 = true) ∨ (z 314 = true) ∨ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1573 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 147 = true))
    (c1618 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c2038 : (z 326 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c1546 : (z 343 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1540 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 258 = true))
    (c1588 : (z 317 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1629 : (z 147 = true) ∨ (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 203 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c2024 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 154 = true))
    (c2027 : (z 269 = true) ∨ (z 211 = true) ∨ (z 213 = true) ∨ ¬ (z 155 = true))
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1634 : (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c1679 : (z 148 = true) ∨ (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c1942 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1978 : (z 154 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    (c1694 : (z 262 = true) ∨ (z 318 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 320 = true))
    (c1735 : (z 320 = true) ∨ (z 262 = true) ∨ (z 264 = true) ∨ ¬ (z 206 = true))
    (c2992 : (z 269 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    : (z 239 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit344 : (z 344 = true) := by
    simpa [neg4, neg3] using c45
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
    simpa [neg3, unit341, unit286] using c2843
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
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg2, neg3, neg4] using c3318
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit233, unit232] using c237
  have unit177 : (z 177 = true) := by
    simpa [unit176, neg1] using c276
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit236 : (z 236 = true) := by
    simpa [unit285, unit290] using c3317
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit236, unit235, unit177] using c3146
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit298 : (z 298 = true) := by
    simpa [neg3, unit296, neg2] using c593
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit234, unit176, neg1] using c280
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit237 : (z 237 = true) := by
    simpa [unit238, neg0] using c483
  have unit179 : (z 179 = true) := by
    simpa [unit235, unit236, unit237] using c386
  have unit180 : (z 180 = true) := by
    simpa [unit238, unit237, unit236] using c437
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit237, unit238, unit235, unit234, unit177, unit176, unit173] using c3136
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit235, unit177, unit179] using c330
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit237, unit179] using c432
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c317
  have unit119 : (z 119 = true) := by
    simpa [unit120, unit121] using c267
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit179] using c373
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, unit176] using c224
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c418
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit118, unit119] using c168
  have unit182 : (z 182 = true) := by
    simpa [unit124, unit181, unit180] using c479
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c467
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit124, unit125, unit182] using c523
  have unit128 : (z 128 = true) := by
    simpa [unit125, unit124, unit182] using c3003
  have unit116 : (z 116 = true) := by
    simpa [unit117, unit118] using c117
  have unit183 : ¬ (z 183 = true) := by
    simpa [neg0, unit125, unit181] using c530
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit126, unit125] using c568
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, unit173] using c72
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit183, neg0, neg2] using c586
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit228 : (z 228 = true) := by
    simpa [unit115, unit172, unit173] using c24
  have unit170 : (z 170 = true) := by
    simpa [unit171, unit115] using c2817
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg2] using c634
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit227 : (z 227 = true) := by
    simpa [unit171, unit228, unit172] using c2828
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit171, unit170, unit227] using c2774
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit186 : (z 186 = true) := by
    simpa [unit242, unit184, unit128] using c677
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit127, unit128, unit185] using c673
  have unit283 : (z 283 = true) := by
    simpa [unit341, unit285, unit227] using c2785
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit284, unit228] using c2781
  have unit225 : (z 225 = true) := by
    simpa [unit169, unit226, unit227] using c2728
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit169, unit170] using c2718
  have unit167 : (z 167 = true) := by
    simpa [unit168, unit169] using c2667
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit129, unit128] using c718
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit224 : (z 224 = true) := by
    simpa [unit168, unit225, unit226] using c2678
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit168, unit167, unit224] using c2624
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit302 : (z 302 = true) := by
    simpa [neg4, unit300, unit244] using c793
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit131 : (z 131 = true) := by
    simpa [unit130, unit129] using c767
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit282, unit283] using c2684
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit166, unit167] using c2568
  have unit164 : (z 164 = true) := by
    simpa [unit165, unit166] using c2517
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit245, unit187] using c832
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit344, unit301] using c848
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit130, unit131, unit188] using c823
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit132, unit131] using c868
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit282] using c2633
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit281, unit167, unit225] using c2630
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg3, unit246, unit302] using c896
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit134 : (z 134 = true) := by
    simpa [unit133, unit132] using c917
  have unit191 : (z 191 = true) := by
    simpa [unit133, unit190, unit189] using c929
  have unit336 : (z 336 = true) := by
    simpa [neg4, unit338, unit280] using c2593
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit223, unit281, unit280] using c2587
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit248, unit134, unit190] using c980
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit133, unit134, unit191] using c973
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit279, unit337, unit336] using c2545
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit135, unit134] using c1018
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit220 : (z 220 = true) := by
    simpa [unit278, unit222, unit164] using c2477
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit165, unit164, unit221] using c2474
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit135] using c1067
  have unit333 : (z 333 = true) := by
    simpa [unit334, unit335] using c2441
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit163, unit164] using c2418
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit308, unit194, unit250] using c1138
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit136, unit137, unit194] using c1123
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit138, unit137] using c1168
  have unit195 : (z 195 = true) := by
    simpa [unit251, unit193, unit137] using c1127
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit276, unit220] using c2381
  have unit332 : (z 332 = true) := by
    simpa [neg3, unit334, unit276] using c2393
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit163] using c2367
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit196 : (z 196 = true) := by
    simpa [unit138, unit195, unit194] using c1179
  have unit140 : (z 140 = true) := by
    simpa [unit139, unit138] using c1217
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit344, unit333] using c2347
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit162, unit161, unit218] using c2324
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit139, unit140, unit197] using c1273
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit141, unit140] using c1318
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg4, unit274, unit332] using c2296
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit160, unit161] using c2268
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit199 : (z 199 = true) := by
    simpa [unit141, unit198, unit197] using c1329
  have unit143 : (z 143 = true) := by
    simpa [unit142, unit141] using c1367
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg3, unit273, unit331] using c2246
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit158 : (z 158 = true) := by
    simpa [unit159, unit160] using c2217
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit200 : (z 200 = true) := by
    simpa [unit142, unit199, unit198] using c1379
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit142, unit143, unit200] using c1423
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit272, unit158, unit216] using c2180
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit159, unit158, unit215] using c2174
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : (z 258 = true) := by
    simpa [unit314, unit256, unit200] using c1435
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit257, unit199] using c1432
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit144, unit143] using c1468
  have unit146 : (z 146 = true) := by
    simpa [unit145, unit144] using c1517
  have unit202 : (z 202 = true) := by
    simpa [unit144, unit201, unit200] using c1479
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit157, unit158] using c2118
  have unit259 : (z 259 = true) := by
    simpa [unit258, unit315, unit257] using c1490
  have unit316 : (z 316 = true) := by
    simpa [neg3, unit314, unit258] using c1493
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit145, unit146, unit203] using c1573
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit147, unit146] using c1618
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg3, unit270, unit328] using c2096
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit213, unit271, unit270] using c2087
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit326, unit212, unit270] using c2038
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit157] using c2067
  have unit317 : ¬ (z 317 = true) := by
    simpa [neg4, unit259, unit315] using c1546
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit316, unit258] using c1540
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit317, unit203, unit259] using c1588
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit205 : (z 205 = true) := by
    simpa [unit147, unit204, unit203] using c1629
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit156, unit155, unit212] using c2024
  have unit211 : (z 211 = true) := by
    simpa [unit269, unit213, unit155] using c2027
  have unit318 : ¬ (z 318 = true) := by
    simpa [unit317, unit316] using c1592
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit261, unit260] using c1634
  have unit206 : (z 206 = true) := by
    simpa [unit148, unit205, unit204] using c1679
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit324, unit325] using c1942
  have unit210 : (z 210 = true) := by
    simpa [unit154, unit211, unit212] using c1978
  have unit319 : (z 319 = true) := by
    simpa [unit318, unit317] using c1641
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit262, unit318, unit319] using c1694
  have unit264 : (z 264 = true) := by
    simpa [unit320, unit262, unit206] using c1735
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit269, unit323, unit268, unit271, unit327] using c2992
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  simpa [unit265, unit264, unit266] using c1834

theorem derive57_3320 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3318 : ¬ (z 234 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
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
    (c276 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c280 : (z 234 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 178 = true))
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c3146 : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c3319 : (z 239 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c484 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c376 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c3218 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ (z 181 = true))
    (c329 : (z 121 = true) ∨ (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 177 = true))
    (c3147 : ¬ (z 178 = true) ∨ (z 179 = true) ∨ (z 234 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true))
    (c478 : (z 124 = true) ∨ (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 182 = true))
    (c532 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 181 = true))
    (c268 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c323 : (z 120 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 122 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c588 : (z 297 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c217 : (z 119 = true) ∨ (z 118 = true) ∨ (z 120 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c174 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 117 = true))
    (c473 : (z 123 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 125 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c118 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c518 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c65 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c567 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c26 : (z 229 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2818 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c630 : (z 241 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c623 : (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 128 = true))
    (c2826 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2767 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c676 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c2775 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2724 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2727 : (z 283 = true) ∨ (z 225 = true) ∨ (z 227 = true) ∨ ¬ (z 169 = true))
    (c725 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c736 : (z 186 = true) ∨ (z 242 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 244 = true))
    (c717 : (z 129 = true) ∨ (z 128 = true) ∨ (z 130 = true))
    (c2738 : (z 340 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2678 : (z 168 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c2668 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c784 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c794 : (z 244 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c777 : (z 244 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 130 = true))
    (c773 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 131 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2617 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c833 : (z 245 = true) ∨ (z 244 = true) ∨ (z 246 = true))
    (c842 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c891 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c818 : (z 131 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c867 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c2574 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 165 = true))
    (c885 : (z 303 = true) ∨ (z 245 = true) ∨ (z 247 = true) ∨ ¬ (z 189 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c923 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 134 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2528 : (z 165 = true) ∨ (z 221 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 223 = true))
    (c2518 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c2467 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c940 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 246 = true))
    (c943 : (z 343 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 247 = true))
    (c932 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 189 = true))
    (c968 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2478 : (z 164 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c2424 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 162 = true))
    (c990 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 247 = true))
    (c998 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 304 = true))
    (c1017 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1029 : (z 135 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c2431 : (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 221 = true))
    (c2435 : (z 334 = true) ∨ (z 276 = true) ∨ (z 278 = true) ∨ ¬ (z 220 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c2368 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c1046 : (z 345 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 307 = true))
    (c1040 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 248 = true))
    (c1073 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 137 = true))
    (c1088 : (z 307 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c1082 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 192 = true))
    (c2389 : (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 277 = true))
    (c2393 : (z 345 = true) ∨ (z 332 = true) ∨ (z 334 = true) ∨ ¬ (z 276 = true))
    (c2331 : (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 219 = true))
    (c2317 : (z 161 = true) ∨ (z 160 = true) ∨ (z 162 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1118 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1129 : (z 137 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c2339 : (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 276 = true))
    (c2347 : (z 331 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 333 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c2274 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 159 = true))
    (c1179 : (z 138 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c1167 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2296 : (z 343 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 332 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c2238 : (z 330 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2218 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1223 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 140 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c2178 : (z 158 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c2124 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 156 = true))
    (c2130 : (z 271 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1268 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c2191 : (z 329 = true) ∨ (z 328 = true) ∨ (z 330 = true))
    (c2133 : (z 271 = true) ∨ (z 270 = true) ∨ (z 272 = true))
    (c2145 : (z 271 = true) ∨ (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 327 = true))
    (c2076 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2087 : (z 213 = true) ∨ (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 269 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1329 : (z 141 = true) ∨ (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true))
    (c1317 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c2041 : (z 326 = true) ∨ (z 325 = true) ∨ (z 327 = true))
    (c2025 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c1974 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 153 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1373 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 143 = true))
    (c1380 : (z 256 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1995 : (z 268 = true) ∨ (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 324 = true))
    (c1977 : (z 268 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 154 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1946 : (z 345 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 325 = true))
    (c1418 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1426 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c1935 : (z 324 = true) ∨ (z 266 = true) ∨ (z 268 = true) ∨ ¬ (z 210 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c1867 : (z 152 = true) ∨ (z 151 = true) ∨ (z 153 = true))
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c2992 : (z 269 = true) ∨ ¬ (z 265 = true) ∨ (z 323 = true) ∨ (z 268 = true) ∨ (z 271 = true) ∨ (z 327 = true))
    (c1467 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1830 : (z 265 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1527 : (z 259 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 145 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    : ¬ (z 178 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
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
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg1, neg2, neg3] using c3318
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit233, unit232] using c237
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
  have unit177 : (z 177 = true) := by
    simpa [unit176, neg0] using c276
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit234, unit176, neg0] using c280
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, unit177] using c231
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit236, unit235, unit177] using c3146
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit298 : (z 298 = true) := by
    simpa [neg2, unit296, neg1] using c593
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3319
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c484
  have unit182 : (z 182 = true) := by
    simpa [unit238, unit239, neg1] using c536
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit293, unit235, unit237] using c385
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, neg0] using c376
  have unit181 : (z 181 = true) := by
    simpa [unit179, neg0] using c3218
  have unit121 : (z 121 = true) := by
    simpa [unit179, neg0, unit177] using c329
  have unit171 : ¬ (z 171 = true) := by
    simpa [neg0, unit179, unit234, unit177, unit176, unit175, unit172] using c3147
  have unit124 : (z 124 = true) := by
    simpa [unit180, unit181, unit182] using c478
  have unit183 : (z 183 = true) := by
    simpa [unit182, unit239, unit181] using c532
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit120, unit121] using c268
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit120, unit121, neg0] using c323
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg1, unit182] using c582
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit297, unit183, unit239] using c588
  have unit118 : (z 118 = true) := by
    simpa [unit119, unit120] using c217
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit122, unit121] using c368
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg1] using c634
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit119, unit118, unit175] using c174
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit123, unit124, unit181] using c473
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit117, unit118] using c118
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c518
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit115 : (z 115 = true) := by
    simpa [unit116, unit117] using c65
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c567
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit229, unit115, unit173] using c26
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit171, unit115] using c2818
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit241, unit127, unit183] using c630
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit126, unit127, unit184] using c623
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit228, unit172] using c2826
  have unit169 : (z 169 = true) := by
    simpa [unit170, unit171] using c2767
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit185, unit184] using c676
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit128, unit127] using c668
  have unit226 : (z 226 = true) := by
    simpa [unit227, unit228] using c2775
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit170, unit169, unit226] using c2724
  have unit225 : (z 225 = true) := by
    simpa [unit283, unit227, unit169] using c2727
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit185] using c725
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit186, unit242, unit243] using c736
  have unit130 : (z 130 = true) := by
    simpa [unit129, unit128] using c717
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit340, unit226, unit284] using c2738
  have unit224 : (z 224 = true) := by
    simpa [unit168, unit225, unit226] using c2678
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit168, unit169] using c2668
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit244, unit243] using c784
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit244, unit300, unit301] using c794
  have unit188 : (z 188 = true) := by
    simpa [unit244, unit186, unit130] using c777
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit129, unit130, unit187] using c773
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit166 : (z 166 = true) := by
    simpa [unit167, unit168] using c2617
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit244] using c833
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c842
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c891
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit131, unit130] using c818
  have unit133 : (z 133 = true) := by
    simpa [unit132, unit131] using c867
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit167, unit166, unit223] using c2574
  have unit247 : (z 247 = true) := by
    simpa [unit303, unit245, unit189] using c885
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit132, unit133, unit190] using c923
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit221 : (z 221 = true) := by
    simpa [unit165, unit222, unit223] using c2528
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit165, unit166] using c2518
  have unit163 : (z 163 = true) := by
    simpa [unit164, unit165] using c2467
  have unit248 : (z 248 = true) := by
    simpa [unit247, unit304, unit246] using c940
  have unit305 : (z 305 = true) := by
    simpa [neg3, unit303, unit247] using c943
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit247, unit189] using c932
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit134, unit133] using c968
  have unit192 : (z 192 = true) := by
    simpa [unit134, unit191, unit190] using c979
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit220 : (z 220 = true) := by
    simpa [unit164, unit221, unit222] using c2478
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit164, unit163, unit220] using c2424
  have unit249 : (z 249 = true) := by
    simpa [unit248, unit305, unit247] using c990
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit344, unit304] using c998
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1017
  have unit193 : (z 193 = true) := by
    simpa [unit135, unit192, unit191] using c1029
  have unit333 : (z 333 = true) := by
    simpa [neg3, unit335, unit277] using c2443
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit277, unit221] using c2431
  have unit276 : (z 276 = true) := by
    simpa [unit334, unit278, unit220] using c2435
  have unit218 : (z 218 = true) := by
    simpa [unit162, unit219, unit220] using c2378
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit162, unit163] using c2368
  have unit307 : ¬ (z 307 = true) := by
    simpa [neg2, unit249, unit305] using c1046
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit306, unit248] using c1040
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit193] using c1073
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit307, unit193, unit249] using c1088
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit250, unit192] using c1082
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit333, unit277] using c2389
  have unit332 : (z 332 = true) := by
    simpa [neg2, unit334, unit276] using c2393
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit275, unit219] using c2331
  have unit160 : (z 160 = true) := by
    simpa [unit161, unit162] using c2317
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1118
  have unit195 : (z 195 = true) := by
    simpa [unit137, unit194, unit193] using c1129
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit332, unit276] using c2339
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit344, unit333] using c2347
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit161, unit160, unit217] using c2274
  have unit196 : (z 196 = true) := by
    simpa [unit138, unit195, unit194] using c1179
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1167
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : ¬ (z 330 = true) := by
    simpa [neg3, unit274, unit332] using c2296
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit330, unit216, unit274] using c2238
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit159, unit160] using c2218
  have unit157 : (z 157 = true) := by
    simpa [unit158, unit159] using c2167
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit196] using c1223
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg2, unit273, unit331] using c2246
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit214 : (z 214 = true) := by
    simpa [unit158, unit215, unit216] using c2178
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit158, unit157, unit214] using c2124
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit271, unit157, unit215] using c2130
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1268
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit330] using c2191
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit272] using c2133
  have unit327 : ¬ (z 327 = true) := by
    simpa [unit271, unit329, unit328] using c2145
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit213, unit214] using c2076
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit156, unit157] using c2068
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit213, unit271, unit270] using c2087
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit199 : (z 199 = true) := by
    simpa [unit141, unit198, unit197] using c1329
  have unit142 : (z 142 = true) := by
    simpa [unit141, unit140] using c1317
  have unit326 : ¬ (z 326 = true) := by
    simpa [neg2, unit270, unit328] using c2096
  have unit325 : (z 325 = true) := by
    simpa [unit326, unit327] using c2041
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit213] using c2025
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit156] using c2017
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit155, unit154, unit211] using c1974
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit141, unit142, unit199] using c1373
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit256, unit142, unit198] using c1380
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit268, unit326, unit325] using c1995
  have unit210 : (z 210 = true) := by
    simpa [unit268, unit212, unit154] using c1977
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit153, unit154] using c1918
  have unit323 : ¬ (z 323 = true) := by
    simpa [neg2, unit267, unit325] using c1946
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit143, unit142] using c1418
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit200, unit199] using c1426
  have unit266 : (z 266 = true) := by
    simpa [unit324, unit268, unit210] using c1935
  have unit209 : (z 209 = true) := by
    simpa [unit153, unit210, unit211] using c1928
  have unit151 : (z 151 = true) := by
    simpa [unit152, unit153] using c1867
  have unit208 : (z 208 = true) := by
    simpa [unit152, unit209, unit210] using c1878
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit269, unit323, unit268, unit271, unit327] using c2992
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit143] using c1467
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit318 : (z 318 = true) := by
    simpa [unit315, unit258, unit314] using c3268
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit265, unit266] using c1834
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit265, unit151, unit209] using c1830
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit207, unit208] using c1776
  have unit203 : (z 203 = true) := by
    simpa [unit259, unit201, unit145] using c1527
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit206, unit264, unit263] using c1737
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  simpa [unit262, unit261, unit318, unit260] using c1640

theorem derive57_3321 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c3320 : ¬ (z 178 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c3318 : ¬ (z 234 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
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
    (c231 : (z 175 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 177 = true))
    (c279 : (z 120 = true) ∨ (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 176 = true))
    (c326 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c3146 : ¬ (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 236 = true) ∨ (z 235 = true) ∨ ¬ (z 177 = true))
    (c181 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 176 = true))
    (c375 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c386 : (z 179 = true) ∨ (z 235 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 237 = true))
    (c494 : (z 238 = true) ∨ (z 294 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 296 = true))
    (c131 : (z 173 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 175 = true))
    (c483 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c542 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c593 : (z 345 = true) ∨ (z 296 = true) ∨ (z 298 = true) ∨ ¬ (z 240 = true))
    (c79 : (z 172 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 174 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c536 : (z 182 = true) ∨ (z 238 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 240 = true))
    (c3150 : ¬ (z 241 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 239 = true) ∨ (z 297 = true) ∨ (z 238 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c480 : (z 238 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c476 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c644 : (z 241 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    (c634 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c587 : (z 183 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c428 : (z 123 = true) ∨ (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 181 = true))
    (c692 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c683 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c582 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 182 = true))
    (c468 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c424 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 122 = true))
    (c741 : (z 300 = true) ∨ (z 299 = true) ∨ (z 301 = true))
    (c517 : (z 125 = true) ∨ (z 124 = true) ∨ (z 126 = true))
    (c368 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 123 = true))
    (c573 : (z 125 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 127 = true))
    (c618 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c274 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 119 = true))
    (c629 : (z 127 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c667 : (z 128 = true) ∨ (z 127 = true) ∨ (z 129 = true))
    (c679 : (z 128 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c723 : (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 130 = true))
    (c732 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 185 = true))
    (c735 : (z 300 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 186 = true))
    (c167 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c768 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c782 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 186 = true))
    (c793 : (z 343 = true) ∨ (z 300 = true) ∨ (z 302 = true) ∨ ¬ (z 244 = true))
    (c790 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 243 = true))
    (c124 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 116 = true))
    (c817 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c829 : (z 131 = true) ∨ (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 187 = true))
    (c873 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 133 = true))
    (c848 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 301 = true))
    (c840 : (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 244 = true))
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c882 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 188 = true))
    (c918 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c929 : (z 133 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c896 : (z 345 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c890 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 245 = true))
    (c13 : (z 115 = true) ∨ (z 171 = true) ∨ (z 116 = true))
    (c24 : (z 115 = true) ∨ (z 228 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 173 = true))
    (c2824 : (z 115 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 170 = true))
    (c938 : (z 304 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c967 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c979 : (z 134 = true) ∨ (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 190 = true))
    (c1023 : (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 136 = true))
    (c942 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2830 : (z 285 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 172 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c984 : (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c1030 : (z 249 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1068 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c991 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2776 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c2725 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c2787 : (z 227 = true) ∨ (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 283 = true))
    (c2717 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c1044 : (z 249 = true) ∨ (z 305 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 307 = true))
    (c1033 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1117 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c2734 : (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 284 = true))
    (c2677 : (z 282 = true) ∨ (z 224 = true) ∨ (z 226 = true) ∨ ¬ (z 168 = true))
    (c2674 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 167 = true))
    (c1092 : (z 307 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 308 = true))
    (c1141 : (z 308 = true) ∨ (z 307 = true) ∨ (z 309 = true))
    (c1086 : (z 193 = true) ∨ (z 249 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 251 = true))
    (c1125 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2683 : (z 282 = true) ∨ (z 281 = true) ∨ (z 283 = true))
    (c2695 : (z 282 = true) ∨ (z 340 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 338 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c1134 : (z 251 = true) ∨ ¬ (z 250 = true) ∨ ¬ (z 252 = true))
    (c1173 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 139 = true))
    (c2642 : (z 338 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 339 = true))
    (c2635 : (z 338 = true) ∨ (z 280 = true) ∨ (z 282 = true) ∨ ¬ (z 224 = true))
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2581 : (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 224 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c1183 : (z 252 = true) ∨ (z 251 = true) ∨ (z 253 = true))
    (c1194 : (z 252 = true) ∨ (z 308 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 310 = true))
    (c3298 : ¬ (z 309 = true) ∨ ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true))
    (c1177 : (z 252 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 138 = true))
    (c1218 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c2591 : (z 337 = true) ∨ (z 336 = true) ∨ (z 338 = true))
    (c2534 : (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 280 = true))
    (c3121 : (z 337 = true) ∨ (z 340 = true) ∨ ¬ (z 335 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ (z 279 = true))
    (c2524 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 164 = true))
    (c2530 : (z 279 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2468 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c1291 : (z 311 = true) ∨ (z 310 = true) ∨ (z 312 = true))
    (c1232 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 195 = true))
    (c1235 : (z 310 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1282 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 196 = true))
    (c1267 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c1323 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 142 = true))
    (c2483 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c2492 : (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 336 = true))
    (c2476 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c2425 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c2417 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c1288 : (z 311 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c1330 : (z 255 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c1368 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c2443 : (z 343 = true) ∨ (z 333 = true) ∨ (z 335 = true) ∨ ¬ (z 277 = true))
    (c2437 : (z 220 = true) ∨ (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 276 = true))
    (c2374 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 161 = true))
    (c1334 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 256 = true))
    (c1383 : (z 256 = true) ∨ (z 255 = true) ∨ (z 257 = true))
    (c1344 : (z 255 = true) ∨ (z 311 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 313 = true))
    (c1376 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c1417 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2395 : (z 276 = true) ∨ (z 334 = true) ∨ ¬ (z 333 = true) ∨ ¬ (z 332 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2333 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c2377 : (z 276 = true) ∨ (z 218 = true) ∨ (z 220 = true) ∨ ¬ (z 162 = true))
    (c2328 : (z 161 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c1392 : (z 313 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1436 : (z 200 = true) ∨ (z 256 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 258 = true))
    (c1425 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c1477 : (z 258 = true) ∨ (z 200 = true) ∨ (z 202 = true) ∨ ¬ (z 144 = true))
    (c1473 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 145 = true))
    (c2342 : (z 332 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 333 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2285 : (z 331 = true) ∨ (z 273 = true) ∨ (z 275 = true) ∨ ¬ (z 217 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1535 : (z 316 = true) ∨ (z 258 = true) ∨ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1529 : (z 145 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c1518 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2231 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 217 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1582 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 202 = true))
    (c1567 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c1623 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 148 = true))
    (c2197 : (z 328 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 330 = true))
    (c2189 : (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 273 = true))
    (c2181 : (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 216 = true))
    (c1643 : (z 345 = true) ∨ (z 317 = true) ∨ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1632 : (z 205 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1668 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2139 : (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 272 = true))
    (c2131 : (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 215 = true))
    (c1682 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 204 = true))
    (c1696 : (z 343 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1690 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 261 = true))
    (c1717 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2088 : (z 327 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 271 = true))
    (c1732 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 205 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c2034 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1983 : (z 268 = true) ∨ (z 267 = true) ∨ (z 269 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1886 : (z 209 = true) ∨ (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 267 = true))
    : ¬ (z 177 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg1, neg2, neg3] using c3320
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
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg1, neg2, neg3] using c3318
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit233, unit232] using c237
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
  have unit175 : (z 175 = true) := by
    simpa [unit176, unit233, neg0] using c231
  have unit120 : (z 120 = true) := by
    simpa [unit178, neg0, unit176] using c279
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, neg0] using c326
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit294, unit236, unit235, neg0] using c3146
  have unit174 : (z 174 = true) := by
    simpa [unit175, unit232, unit176] using c181
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c375
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit179, unit235, unit236] using c386
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit238, unit294, unit295] using c494
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit231, unit175] using c131
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit237] using c483
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit296, unit295] using c542
  have unit298 : (z 298 = true) := by
    simpa [neg2, unit296, neg1] using c593
  have unit172 : (z 172 = true) := by
    simpa [unit173, unit230, unit174] using c79
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit182 : (z 182 = true) := by
    simpa [unit238, unit239, neg1] using c536
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit180, unit239, unit297, unit238] using c3150
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit238, unit180, unit182] using c480
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit182] using c476
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit241, unit297, unit298] using c644
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit241, neg1] using c634
  have unit183 : (z 183 = true) := by
    simpa [unit241, neg1, unit239] using c587
  have unit123 : (z 123 = true) := by
    simpa [unit179, unit180, unit181] using c428
  have unit300 : ¬ (z 300 = true) := by
    simpa [unit299, unit298] using c692
  have unit243 : (z 243 = true) := by
    simpa [unit242, unit241] using c683
  have unit184 : (z 184 = true) := by
    simpa [unit183, neg1, unit182] using c582
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit124, unit123] using c468
  have unit122 : ¬ (z 122 = true) := by
    simpa [unit124, unit123, unit180] using c424
  have unit301 : (z 301 = true) := by
    simpa [unit300, unit299] using c741
  have unit126 : (z 126 = true) := by
    simpa [unit125, unit124] using c517
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit122, unit123] using c368
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit125, unit126, unit183] using c573
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c618
  have unit119 : ¬ (z 119 = true) := by
    simpa [unit121, unit120, neg0] using c274
  have unit185 : (z 185 = true) := by
    simpa [unit127, unit184, unit183] using c629
  have unit129 : (z 129 = true) := by
    simpa [unit128, unit127] using c667
  have unit186 : (z 186 = true) := by
    simpa [unit128, unit185, unit184] using c679
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit119, unit120] using c218
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit128, unit129, unit186] using c723
  have unit187 : (z 187 = true) := by
    simpa [unit186, unit243, unit185] using c732
  have unit244 : (z 244 = true) := by
    simpa [unit300, unit242, unit186] using c735
  have unit117 : (z 117 = true) := by
    simpa [unit118, unit119] using c167
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit130, unit129] using c768
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit244, unit186] using c782
  have unit302 : (z 302 = true) := by
    simpa [neg3, unit300, unit244] using c793
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit301, unit243] using c790
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit118, unit117, unit174] using c124
  have unit132 : (z 132 = true) := by
    simpa [unit131, unit130] using c817
  have unit189 : (z 189 = true) := by
    simpa [unit131, unit188, unit187] using c829
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit131, unit132, unit189] using c873
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit344, unit301] using c848
  have unit246 : (z 246 = true) := by
    simpa [unit245, unit302, unit244] using c840
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit116, unit117] using c66
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit246, unit188] using c882
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c918
  have unit191 : (z 191 = true) := by
    simpa [unit133, unit190, unit189] using c929
  have unit304 : ¬ (z 304 = true) := by
    simpa [neg2, unit246, unit302] using c896
  have unit247 : (z 247 = true) := by
    simpa [unit246, unit303, unit245] using c890
  have unit171 : (z 171 = true) := by
    simpa [unit115, unit116] using c13
  have unit228 : (z 228 = true) := by
    simpa [unit115, unit172, unit173] using c24
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit115, unit171, unit228] using c2824
  have unit248 : ¬ (z 248 = true) := by
    simpa [unit304, unit190, unit246] using c938
  have unit135 : (z 135 = true) := by
    simpa [unit134, unit133] using c967
  have unit192 : (z 192 = true) := by
    simpa [unit134, unit191, unit190] using c979
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit134, unit135, unit192] using c1023
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c942
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit285, unit171, unit172] using c2830
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit170, unit171] using c2768
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit248, unit247] using c984
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit249, unit135, unit191] using c1030
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit136, unit135] using c1068
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c991
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit227, unit228] using c2776
  have unit225 : (z 225 = true) := by
    simpa [unit226, unit227] using c2725
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit227, unit285, unit284] using c2787
  have unit168 : (z 168 = true) := by
    simpa [unit169, unit170] using c2717
  have unit307 : ¬ (z 307 = true) := by
    simpa [unit249, unit305, unit306] using c1044
  have unit250 : (z 250 = true) := by
    simpa [unit249, unit248] using c1033
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit193, unit192] using c1076
  have unit138 : (z 138 = true) := by
    simpa [unit137, unit136] using c1117
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit283, unit284] using c2734
  have unit224 : (z 224 = true) := by
    simpa [unit282, unit226, unit168] using c2677
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit169, unit168, unit225] using c2674
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit307, unit306] using c1092
  have unit309 : (z 309 = true) := by
    simpa [unit308, unit307] using c1141
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit193, unit249, unit250] using c1086
  have unit195 : (z 195 = true) := by
    simpa [unit194, unit193] using c1125
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit283] using c2683
  have unit338 : ¬ (z 338 = true) := by
    simpa [unit282, unit340, unit339] using c2695
  have unit223 : (z 223 = true) := by
    simpa [unit224, unit281, unit225] using c2631
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit167, unit168] using c2618
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit251, unit250] using c1134
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit137, unit138, unit195] using c1173
  have unit337 : ¬ (z 337 = true) := by
    simpa [unit338, unit339] using c2642
  have unit280 : (z 280 = true) := by
    simpa [unit338, unit282, unit224] using c2635
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit337, unit223, unit281] using c2588
  have unit222 : (z 222 = true) := by
    simpa [unit223, unit280, unit224] using c2581
  have unit165 : (z 165 = true) := by
    simpa [unit166, unit167] using c2567
  have unit253 : (z 253 = true) := by
    simpa [unit252, unit251] using c1183
  have unit310 : ¬ (z 310 = true) := by
    simpa [unit252, unit308, unit309] using c1194
  have unit311 : ¬ (z 311 = true) := by
    simpa [unit309, unit308, unit252] using c3298
  have unit196 : (z 196 = true) := by
    simpa [unit252, unit194, unit138] using c1177
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit139, unit138] using c1218
  have unit336 : (z 336 = true) := by
    simpa [unit337, unit338] using c2591
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit279, unit280] using c2534
  have unit335 : ¬ (z 335 = true) := by
    simpa [unit337, unit340, unit282, unit281, unit279] using c3121
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit166, unit165, unit222] using c2524
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit279, unit165, unit223] using c2530
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit164, unit165] using c2468
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit310] using c1291
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit253, unit195] using c1232
  have unit254 : (z 254 = true) := by
    simpa [unit310, unit252, unit196] using c1235
  have unit198 : (z 198 = true) := by
    simpa [unit197, unit254, unit196] using c1282
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit139] using c1267
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit140, unit141, unit198] using c1323
  have unit277 : (z 277 = true) := by
    simpa [unit278, unit279] using c2483
  have unit334 : ¬ (z 334 = true) := by
    simpa [unit335, unit336] using c2492
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit221, unit222] using c2476
  have unit219 : (z 219 = true) := by
    simpa [unit220, unit221] using c2425
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c2417
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit311, unit197, unit253] using c1288
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit255, unit141, unit197] using c1330
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit141] using c1368
  have unit333 : (z 333 = true) := by
    simpa [neg3, unit335, unit277] using c2443
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit220, unit278, unit277] using c2437
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit163, unit162, unit219] using c2374
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit255, unit254] using c1334
  have unit257 : (z 257 = true) := by
    simpa [unit256, unit255] using c1383
  have unit313 : ¬ (z 313 = true) := by
    simpa [unit255, unit311, unit312] using c1344
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit199, unit198] using c1376
  have unit144 : (z 144 = true) := by
    simpa [unit143, unit142] using c1417
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit276, unit334, unit333] using c2395
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit276, unit277] using c2384
  have unit274 : (z 274 = true) := by
    simpa [unit275, unit276] using c2333
  have unit218 : (z 218 = true) := by
    simpa [unit276, unit220, unit162] using c2377
  have unit217 : (z 217 = true) := by
    simpa [unit161, unit218, unit219] using c2328
  have unit314 : ¬ (z 314 = true) := by
    simpa [unit313, unit312] using c1392
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit200, unit256, unit257] using c1436
  have unit201 : (z 201 = true) := by
    simpa [unit200, unit199] using c1425
  have unit202 : (z 202 = true) := by
    simpa [unit258, unit200, unit144] using c1477
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit143, unit144, unit201] using c1473
  have unit331 : ¬ (z 331 = true) := by
    simpa [unit332, unit333] using c2342
  have unit330 : (z 330 = true) := by
    simpa [neg3, unit332, unit274] using c2293
  have unit273 : (z 273 = true) := by
    simpa [unit331, unit275, unit217] using c2285
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit274, unit218] using c2281
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit318 : (z 318 = true) := by
    simpa [unit315, unit258, unit314] using c3268
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit260 : (z 260 = true) := by
    simpa [unit316, unit258, unit202] using c1535
  have unit203 : (z 203 = true) := by
    simpa [unit145, unit202, unit201] using c1529
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit145, unit144] using c1518
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit329 : (z 329 = true) := by
    simpa [neg2, unit331, unit273] using c2243
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit273, unit217] using c2231
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit204 : (z 204 = true) := by
    simpa [unit203, unit260, unit202] using c1582
  have unit147 : (z 147 = true) := by
    simpa [unit146, unit145] using c1567
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit146, unit147, unit204] using c1623
  have unit328 : (z 328 = true) := by
    simpa [unit329, unit344, unit330] using c2197
  have unit271 : (z 271 = true) := by
    simpa [unit272, unit329, unit273] using c2189
  have unit214 : (z 214 = true) := by
    simpa [unit215, unit272, unit216] using c2181
  have unit319 : (z 319 = true) := by
    simpa [neg2, unit317, unit261] using c1643
  have unit205 : (z 205 = true) := by
    simpa [unit204, unit261, unit203] using c1632
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit148, unit147] using c1668
  have unit327 : ¬ (z 327 = true) := by
    simpa [neg3, unit271, unit329] using c2146
  have unit270 : (z 270 = true) := by
    simpa [unit271, unit328, unit272] using c2139
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit271, unit215] using c2131
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit262, unit204] using c1682
  have unit320 : ¬ (z 320 = true) := by
    simpa [neg3, unit262, unit318] using c1696
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit319, unit261] using c1690
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit148] using c1717
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit327, unit213, unit271] using c2088
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit263, unit205] using c1732
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit320, unit206, unit262] using c1738
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit263] using c1784
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit264, unit150, unit206] using c1780
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit269, unit270] using c2034
  have unit267 : (z 267 = true) := by
    simpa [unit268, unit269] using c1983
  have unit266 : (z 266 = true) := by
    simpa [unit265, unit264] using c1833
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c1826
  simpa [unit209, unit265, unit266, unit267] using c1886

theorem derive57_3322 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c2792 : (z 341 = true) ∨ ¬ (z 340 = true) ∨ ¬ (z 342 = true))
    (c2741 : (z 340 = true) ∨ (z 339 = true) ∨ (z 341 = true))
    (c3077 : (z 288 = true) ∨ ¬ (z 289 = true))
    (c3227 : (z 233 = true) ∨ ¬ (z 289 = true))
    (c195 : (z 232 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c189 : (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 233 = true))
    (c139 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 232 = true))
    (c95 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 288 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c3318 : ¬ (z 234 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c284 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c237 : (z 176 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3320 : ¬ (z 178 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3321 : ¬ (z 177 = true) ∨ ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c232 : (z 177 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 175 = true))
    (c325 : (z 178 = true) ∨ (z 177 = true) ∨ (z 179 = true))
    (c176 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c125 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c426 : (z 180 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c475 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c86 : (z 287 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 231 = true))
    (c80 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 172 = true))
    (c538 : (z 296 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c534 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c2833 : (z 285 = true) ∨ (z 284 = true) ∨ (z 229 = true))
    (c22 : (z 172 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 173 = true))
    (c2825 : (z 228 = true) ∨ (z 227 = true) ∨ (z 172 = true))
    (c548 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 295 = true))
    (c596 : (z 345 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c531 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 183 = true))
    (c2785 : (z 341 = true) ∨ (z 283 = true) ∨ (z 285 = true) ∨ ¬ (z 227 = true))
    (c2782 : (z 228 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 226 = true))
    (c590 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 239 = true))
    (c642 : (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 299 = true))
    (c576 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c2736 : (z 226 = true) ∨ (z 282 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 284 = true))
    (c2726 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c691 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c625 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c637 : (z 184 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c2693 : (z 345 = true) ∨ (z 338 = true) ∨ (z 340 = true) ∨ ¬ (z 282 = true))
    (c2689 : (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 339 = true) ∨ ¬ (z 283 = true))
    (c2675 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c688 : (z 299 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c734 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c681 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 186 = true))
    (c2647 : (z 337 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 339 = true))
    (c2639 : (z 280 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 338 = true) ∨ ¬ (z 282 = true))
    (c2632 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 223 = true))
    (c744 : (z 243 = true) ∨ (z 299 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 301 = true))
    (c783 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c726 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c775 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c2589 : (z 279 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 337 = true) ∨ ¬ (z 281 = true))
    (c2596 : (z 343 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 336 = true) ∨ ¬ (z 338 = true))
    (c2576 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c792 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c831 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 189 = true))
    (c835 : (z 302 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 188 = true))
    (c2546 : (z 345 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 335 = true) ∨ ¬ (z 337 = true))
    (c2536 : (z 222 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c2525 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c841 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c876 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c925 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c887 : (z 189 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c893 : (z 345 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 246 = true))
    (c2491 : (z 335 = true) ∨ (z 334 = true) ∨ (z 336 = true))
    (c2488 : (z 335 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c2482 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 220 = true))
    (c937 : (z 190 = true) ∨ (z 248 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 246 = true))
    (c981 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 192 = true))
    (c946 : (z 343 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2434 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2445 : (z 277 = true) ∨ (z 335 = true) ∨ ¬ (z 334 = true) ∨ ¬ (z 333 = true))
    (c2426 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 221 = true))
    (c2375 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c1026 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1075 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c992 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c1041 : (z 306 = true) ∨ (z 305 = true) ∨ (z 307 = true))
    (c988 : (z 305 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 247 = true) ∨ ¬ (z 249 = true))
    (c2392 : (z 333 = true) ∨ ¬ (z 332 = true) ∨ ¬ (z 334 = true))
    (c2335 : (z 332 = true) ∨ (z 274 = true) ∨ (z 276 = true) ∨ ¬ (z 218 = true))
    (c2332 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 217 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c2341 : (z 332 = true) ∨ (z 331 = true) ∨ (z 333 = true))
    (c2289 : (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 331 = true) ∨ ¬ (z 275 = true))
    (c2293 : (z 343 = true) ∨ (z 330 = true) ∨ (z 332 = true) ∨ ¬ (z 274 = true))
    (c2276 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1135 : (z 308 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 194 = true))
    (c2246 : (z 345 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 329 = true) ∨ ¬ (z 331 = true))
    (c2239 : (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 274 = true))
    (c2182 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 214 = true))
    (c2188 : (z 329 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c1131 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 195 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1193 : (z 345 = true) ∨ (z 308 = true) ∨ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2126 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c2075 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c1187 : (z 195 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c1176 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c1240 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 252 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1243 : (z 343 = true) ∨ (z 309 = true) ∨ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1225 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c1281 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 198 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1976 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c1290 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 253 = true))
    (c1298 : (z 312 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 310 = true))
    (c1326 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3274 : ¬ (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 253 = true))
    (c1346 : (z 345 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 311 = true) ∨ ¬ (z 313 = true))
    (c1387 : (z 199 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c1375 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c1431 : (z 199 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 201 = true))
    (c2868 : (z 214 = true) ∨ (z 266 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1396 : (z 343 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 314 = true))
    (c1441 : (z 314 = true) ∨ (z 313 = true) ∨ (z 315 = true))
    (c1438 : (z 314 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 258 = true))
    (c1476 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1494 : (z 258 = true) ∨ (z 314 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 316 = true))
    (c3268 : ¬ (z 315 = true) ∨ (z 258 = true) ∨ (z 314 = true) ∨ (z 318 = true))
    (c1484 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c1525 : (z 202 = true) ∨ (z 201 = true) ∨ (z 203 = true))
    (c1826 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c1775 : (z 207 = true) ∨ (z 206 = true) ∨ (z 208 = true))
    (c1897 : (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 324 = true))
    (c1889 : (z 265 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 267 = true))
    (c1542 : (z 316 = true) ∨ ¬ (z 315 = true) ∨ ¬ (z 317 = true))
    (c1533 : (z 259 = true) ∨ (z 258 = true) ∨ (z 260 = true))
    (c1585 : (z 317 = true) ∨ (z 259 = true) ∨ (z 261 = true) ∨ ¬ (z 203 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1839 : (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 266 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1792 : (z 321 = true) ∨ ¬ (z 320 = true) ∨ ¬ (z 322 = true))
    (c1738 : (z 320 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit291 : ¬ (z 291 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c3313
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
  have unit340 : ¬ (z 340 = true) := by
    simpa [unit341, unit342] using c2792
  have unit339 : (z 339 = true) := by
    simpa [unit340, unit341] using c2741
  have unit288 : (z 288 = true) := by
    simpa [unit289] using c3077
  have unit233 : (z 233 = true) := by
    simpa [unit289] using c3227
  have unit232 : (z 232 = true) := by
    simpa [unit290, unit289, unit288] using c195
  have unit231 : (z 231 = true) := by
    simpa [unit232, unit289, unit233] using c189
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit288, unit232] using c139
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit286, unit344, unit288] using c95
  have unit292 : (z 292 = true) := by
    simpa [unit291, unit290] using c291
  have unit234 : ¬ (z 234 = true) := by
    simpa [neg0, neg1, neg2] using c3318
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit234, unit233] using c284
  have unit176 : (z 176 = true) := by
    simpa [unit234, unit233, unit232] using c237
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit235, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg0, neg1, neg2] using c3320
  have unit177 : ¬ (z 177 = true) := by
    simpa [neg0, neg1, neg2] using c3321
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit177, unit176, unit233] using c232
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit177] using c325
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit175, unit176] using c176
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit178, unit179, unit236] using c381
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit235, unit179] using c385
  have unit173 : (z 173 = true) := by
    simpa [unit174, unit175] using c125
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit180, unit179] using c426
  have unit182 : (z 182 = true) := by
    simpa [unit181, unit180] using c475
  have unit238 : (z 238 = true) := by
    simpa [unit180, unit237, unit236] using c437
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit287, unit173, unit231] using c86
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit174, unit173, unit230] using c80
  have unit296 : (z 296 = true) := by
    simpa [unit182, unit238, neg0] using c538
  have unit239 : (z 239 = true) := by
    simpa [unit238, neg0] using c534
  have unit284 : (z 284 = true) := by
    simpa [unit285, unit229] using c2833
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit172, unit173] using c22
  have unit227 : (z 227 = true) := by
    simpa [unit228, unit172] using c2825
  have unit297 : (z 297 = true) := by
    simpa [unit296, unit344, unit295] using c548
  have unit298 : ¬ (z 298 = true) := by
    simpa [neg1, neg0, unit296] using c596
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit181, unit182, unit239] using c531
  have unit283 : (z 283 = true) := by
    simpa [unit341, unit285, unit227] using c2785
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit228, unit227, unit284] using c2782
  have unit241 : (z 241 = true) := by
    simpa [neg0, unit297, unit239] using c590
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit298, unit297] using c642
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit183, unit182] using c576
  have unit282 : (z 282 = true) := by
    simpa [unit226, unit283, unit284] using c2736
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit226, unit227] using c2726
  have unit300 : (z 300 = true) := by
    simpa [unit299, unit298] using c691
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit183] using c625
  have unit242 : (z 242 = true) := by
    simpa [unit184, unit241, neg0] using c637
  have unit338 : (z 338 = true) := by
    simpa [neg1, unit340, unit282] using c2693
  have unit281 : (z 281 = true) := by
    simpa [unit282, unit339, unit283] using c2689
  have unit224 : (z 224 = true) := by
    simpa [unit225, unit226] using c2675
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit299, unit185, unit241] using c688
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c734
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit184, unit185, unit242] using c681
  have unit337 : (z 337 = true) := by
    simpa [unit338, unit344, unit339] using c2647
  have unit280 : (z 280 = true) := by
    simpa [unit281, unit338, unit282] using c2639
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit225, unit224, unit281] using c2632
  have unit301 : ¬ (z 301 = true) := by
    simpa [unit243, unit299, unit300] using c744
  have unit245 : (z 245 = true) := by
    simpa [unit244, unit243] using c783
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c726
  have unit188 : (z 188 = true) := by
    simpa [unit187, unit186] using c775
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit337, unit281] using c2589
  have unit336 : ¬ (z 336 = true) := by
    simpa [neg2, unit280, unit338] using c2596
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit223, unit224] using c2576
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit301, unit300] using c792
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit245] using c831
  have unit246 : (z 246 = true) := by
    simpa [unit302, unit244, unit188] using c835
  have unit335 : ¬ (z 335 = true) := by
    simpa [neg1, unit279, unit337] using c2546
  have unit278 : (z 278 = true) := by
    simpa [unit222, unit279, unit280] using c2536
  have unit221 : (z 221 = true) := by
    simpa [unit222, unit223] using c2525
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit301] using c841
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit188] using c876
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit189] using c925
  have unit247 : (z 247 = true) := by
    simpa [unit189, unit246, unit245] using c887
  have unit304 : (z 304 = true) := by
    simpa [neg1, unit302, unit246] using c893
  have unit334 : (z 334 = true) := by
    simpa [unit335, unit336] using c2491
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit335, unit221, unit279] using c2488
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit222, unit221, unit278] using c2482
  have unit248 : (z 248 = true) := by
    simpa [unit190, unit247, unit246] using c937
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit190, unit191, unit248] using c981
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg2, unit247, unit303] using c946
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit277, unit278] using c2434
  have unit275 : (z 275 = true) := by
    simpa [unit276, unit277] using c2383
  have unit333 : ¬ (z 333 = true) := by
    simpa [unit277, unit335, unit334] using c2445
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit220, unit221] using c2426
  have unit218 : (z 218 = true) := by
    simpa [unit219, unit220] using c2375
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit192, unit191] using c1026
  have unit194 : (z 194 = true) := by
    simpa [unit193, unit192] using c1075
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c992
  have unit307 : (z 307 = true) := by
    simpa [unit306, unit305] using c1041
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit305, unit191, unit247] using c988
  have unit332 : ¬ (z 332 = true) := by
    simpa [unit333, unit334] using c2392
  have unit274 : (z 274 = true) := by
    simpa [unit332, unit276, unit218] using c2335
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit219, unit218, unit275] using c2332
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, unit248] using c1034
  have unit331 : (z 331 = true) := by
    simpa [unit332, unit333] using c2341
  have unit273 : (z 273 = true) := by
    simpa [unit274, unit331, unit275] using c2289
  have unit330 : (z 330 = true) := by
    simpa [neg2, unit332, unit274] using c2293
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit217, unit218] using c2276
  have unit215 : (z 215 = true) := by
    simpa [unit216, unit217] using c2225
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, unit306, unit307] using c1094
  have unit252 : (z 252 = true) := by
    simpa [unit308, unit250, unit194] using c1135
  have unit329 : ¬ (z 329 = true) := by
    simpa [neg1, unit273, unit331] using c2246
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit330, unit274] using c2239
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit216, unit215, unit272] using c2182
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit329, unit215, unit273] using c2188
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, unit251] using c1131
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, unit307] using c1142
  have unit310 : (z 310 = true) := by
    simpa [neg1, unit308, unit252] using c1193
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, unit330] using c2192
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit214, unit215] using c2126
  have unit212 : (z 212 = true) := by
    simpa [unit213, unit214] using c2075
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit253 : (z 253 = true) := by
    simpa [unit195, unit252, unit251] using c1187
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit195, unit194] using c1176
  have unit254 : (z 254 = true) := by
    simpa [unit253, unit310, unit252] using c1240
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit213, unit212, unit269] using c2032
  have unit311 : (z 311 = true) := by
    simpa [neg2, unit309, unit253] using c1243
  have unit197 : (z 197 = true) := by
    simpa [unit196, unit195] using c1225
  have unit198 : ¬ (z 198 = true) := by
    simpa [unit196, unit197, unit254] using c1281
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit211, unit212] using c1976
  have unit209 : (z 209 = true) := by
    simpa [unit210, unit211] using c1925
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit311, unit253] using c1290
  have unit312 : (z 312 = true) := by
    simpa [unit311, unit344, unit310] using c1298
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit198, unit197] using c1326
  have unit268 : (z 268 = true) := by
    simpa [unit326, unit270, unit212] using c2035
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit312, unit253] using c3274
  have unit313 : ¬ (z 313 = true) := by
    simpa [neg1, unit255, unit311] using c1346
  have unit257 : (z 257 = true) := by
    simpa [unit199, unit256, unit255] using c1387
  have unit200 : (z 200 = true) := by
    simpa [unit199, unit198] using c1375
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit199, unit200, unit257] using c1431
  have unit266 : (z 266 = true) := by
    simpa [unit214, unit215, unit268, unit269] using c2868
  have unit267 : (z 267 = true) := by
    simpa [unit211, unit268, unit269] using c1986
  have unit314 : ¬ (z 314 = true) := by
    simpa [neg2, unit256, unit312] using c1396
  have unit315 : (z 315 = true) := by
    simpa [unit314, unit313] using c1441
  have unit258 : ¬ (z 258 = true) := by
    simpa [unit314, unit200, unit256] using c1438
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, unit200] using c1476
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit210, unit209, unit266] using c1882
  have unit323 : (z 323 = true) := by
    simpa [neg1, unit325, unit267] using c1943
  have unit316 : ¬ (z 316 = true) := by
    simpa [unit258, unit314, unit315] using c1494
  have unit318 : (z 318 = true) := by
    simpa [unit315, unit258, unit314] using c3268
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit258, unit257] using c1484
  have unit203 : (z 203 = true) := by
    simpa [unit202, unit201] using c1525
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit208, unit209] using c1826
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit208] using c1775
  have unit322 : (z 322 = true) := by
    simpa [unit323, unit344, unit324] using c1897
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit323, unit267] using c1889
  have unit317 : ¬ (z 317 = true) := by
    simpa [unit316, unit315] using c1542
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit258] using c1533
  have unit261 : (z 261 = true) := by
    simpa [unit317, unit259, unit203] using c1585
  have unit321 : ¬ (z 321 = true) := by
    simpa [neg2, unit265, unit323] using c1846
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit322, unit266] using c1839
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit321, unit322] using c1792
  simpa [unit320, unit206, unit262, unit264] using c1738

theorem derive57_3323 (z : ℕ → Bool)
    (c3313 : ¬ (z 291 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c3084 : ¬ (z 290 = true) ∨ ¬ (z 344 = true) ∨ (z 291 = true))
    (c291 : (z 291 = true) ∨ (z 290 = true) ∨ (z 292 = true))
    (c344 : (z 235 = true) ∨ (z 291 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 293 = true))
    (c392 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c441 : (z 294 = true) ∨ (z 293 = true) ∨ (z 295 = true))
    (c3322 : ¬ (z 240 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c241 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c2858 : ¬ (z 286 = true) ∨ ¬ (z 289 = true))
    (c2861 : ¬ (z 289 = true) ∨ (z 342 = true) ∨ ¬ (z 344 = true))
    (c3131 : ¬ (z 342 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 341 = true))
    (c2843 : (z 345 = true) ∨ (z 341 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true))
    (c3317 : (z 236 = true) ∨ (z 285 = true) ∨ (z 290 = true))
    (c381 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 180 = true))
    (c385 : (z 293 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 179 = true))
    (c437 : (z 180 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c490 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 237 = true))
    (c493 : (z 343 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 238 = true))
    (c540 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 238 = true))
    : ¬ (z 179 = true) ∨ (z 178 = true) ∨ (z 235 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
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
  have unit293 : ¬ (z 293 = true) := by
    simpa [neg2, unit291, unit292] using c344
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit293, unit292] using c392
  have unit295 : (z 295 = true) := by
    simpa [unit294, unit293] using c441
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg3, neg4] using c3322
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c241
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
  have unit180 : ¬ (z 180 = true) := by
    simpa [neg1, neg0, unit236] using c381
  have unit237 : (z 237 = true) := by
    simpa [unit293, neg2, neg0] using c385
  have unit238 : (z 238 = true) := by
    simpa [unit180, unit237, unit236] using c437
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit295, unit237] using c490
  have unit296 : (z 296 = true) := by
    simpa [neg4, unit294, unit238] using c493
  simpa [unit240, unit239, unit296, unit238] using c540

theorem derive57_3324 (z : ℕ → Bool)
    (c2588 : (z 337 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2584 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c2637 : (z 224 = true) ∨ (z 282 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 280 = true))
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2631 : (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 225 = true))
    : ¬ (z 279 = true) ∨ (z 337 = true) ∨ ¬ (z 281 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit223 : ¬ (z 223 = true) := by
    simpa [neg1, neg0, neg2] using c2588
  have unit280 : (z 280 = true) := by
    simpa [neg0, neg2] using c2584
  have unit224 : (z 224 = true) := by
    simpa [neg3, neg2, unit280] using c2637
  have unit225 : (z 225 = true) := by
    simpa [unit224, neg4] using c2676
  simpa [unit223, unit224, neg2, unit225] using c2631

theorem derive57_3325 (z : ℕ → Bool)
    (c66 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c117 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c218 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c173 : (z 117 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 119 = true))
    : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 175 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg0, neg1] using c66
  have unit118 : (z 118 = true) := by
    simpa [unit117, neg0] using c117
  have unit119 : (z 119 = true) := by
    simpa [unit118, neg2] using c218
  simpa [unit117, unit118, neg3, unit119] using c173

theorem derive57_3326 (z : ℕ → Bool)
    (c2676 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2680 : (z 282 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c2729 : (z 169 = true) ∨ (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 225 = true))
    (c2723 : (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 170 = true))
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    : ¬ (z 224 = true) ∨ ¬ (z 171 = true) ∨ (z 282 = true) ∨ ¬ (z 226 = true) ∨ (z 227 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit225 : (z 225 = true) := by
    simpa [neg0, neg3] using c2676
  have unit168 : ¬ (z 168 = true) := by
    simpa [neg2, neg0, neg3] using c2680
  have unit169 : (z 169 = true) := by
    simpa [neg4, neg3, unit225] using c2729
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit168, unit169, neg3] using c2723
  simpa [unit170, unit169, neg1] using c2768

theorem derive57_3327 (z : ℕ → Bool)
    (c2768 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2772 : (z 227 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2809 : (z 114 = true) ∨ (z 113 = true) ∨ (z 58 = true))
    (c11 : (z 114 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 59 = true))
    (c58 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c109 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c165 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 62 = true))
    (c210 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c259 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c315 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 65 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c360 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c3177 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ (z 67 = true))
    (c417 : (z 123 = true) ∨ (z 122 = true) ∨ (z 124 = true))
    (c465 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 68 = true))
    (c469 : (z 181 = true) ∨ (z 123 = true) ∨ (z 125 = true) ∨ ¬ (z 67 = true))
    (c521 : (z 68 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    : ¬ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 171 = true) ∨ (z 227 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 181 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit170 : (z 170 = true) := by
    simpa [neg0, neg4] using c2768
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg5, neg0, neg4] using c2772
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg7, unit170, neg6] using c2822
  have unit58 : (z 58 = true) := by
    simpa [unit114, unit113] using c2809
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit114, unit58, neg6] using c11
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c58
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c109
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, neg3] using c165
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c210
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c259
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, neg2] using c315
  have unit122 : ¬ (z 122 = true) := by
    simpa [neg11, unit64, neg10] using c322
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c360
  have unit67 : (z 67 = true) := by
    simpa [unit65, unit64] using c3177
  have unit124 : (z 124 = true) := by
    simpa [neg8, unit122] using c417
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit124] using c465
  have unit125 : (z 125 = true) := by
    simpa [neg9, neg8, unit67] using c469
  simpa [unit68, neg1, unit125, unit124] using c521

theorem derive57_3328 (z : ℕ → Bool)
    (c2822 : (z 228 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 115 = true))
    (c2770 : (z 113 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c2810 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 58 = true))
    (c5 : (z 58 = true) ∨ (z 114 = true) ∨ (z 59 = true))
    (c63 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 60 = true))
    (c110 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c159 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c215 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 63 = true))
    (c260 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c309 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c321 : (z 64 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c519 : (z 182 = true) ∨ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 68 = true))
    : ¬ (z 170 = true) ∨ (z 169 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true) ∨ (z 228 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit114 : ¬ (z 114 = true) := by
    simpa [neg8, neg0, neg7] using c2822
  have unit113 : (z 113 = true) := by
    simpa [neg1, neg0, neg5] using c2770
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit114, unit113] using c2810
  have unit59 : (z 59 = true) := by
    simpa [unit58, unit114] using c5
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, unit59, neg6] using c63
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit60, unit59] using c110
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit60] using c159
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit61, unit62, neg4] using c215
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit63, unit62] using c260
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c309
  have unit122 : (z 122 = true) := by
    simpa [unit64, neg3, neg11] using c321
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit122] using c365
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg9, unit122] using c418
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c410
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c459
  simpa [neg10, unit124, neg2, unit68] using c519

theorem derive57_3329 (z : ℕ → Bool)
    (c371 : (z 65 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c322 : (z 178 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 122 = true))
    (c418 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c365 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 66 = true))
    (c519 : (z 182 = true) ∨ (z 124 = true) ∨ (z 126 = true) ∨ ¬ (z 68 = true))
    (c410 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c459 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    : ¬ (z 122 = true) ∨ (z 126 = true) ∨ ¬ (z 121 = true) ∨ (z 123 = true) ∨ (z 182 = true) ∨ ¬ (z 120 = true) ∨ (z 178 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit65 : (z 65 = true) := by
    simpa [neg3, neg0, neg2] using c371
  have unit64 : ¬ (z 64 = true) := by
    simpa [neg6, neg5, neg0] using c322
  have unit124 : ¬ (z 124 = true) := by
    simpa [neg3, neg0] using c418
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, neg0] using c365
  have unit68 : ¬ (z 68 = true) := by
    simpa [neg4, unit124, neg1] using c519
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c410
  simpa [unit67, unit66, unit68] using c459

theorem derive57_3330 (z : ℕ → Bool)
    (c780 : (z 244 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c776 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c728 : (z 129 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c724 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 128 = true))
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    : ¬ (z 188 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 186 = true) ∨ (z 244 = true) ∨ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit130 : ¬ (z 130 = true) := by
    simpa [neg3, neg2, neg0] using c780
  have unit187 : (z 187 = true) := by
    simpa [neg2, neg0] using c776
  have unit129 : (z 129 = true) := by
    simpa [neg4, neg2, unit187] using c728
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit130, unit129, neg2] using c724
  simpa [unit128, neg1, unit129] using c668

theorem derive57_3331 (z : ℕ → Bool)
    (c668 : (z 128 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c672 : (z 185 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 129 = true))
    (c620 : (z 70 = true) ∨ (z 126 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 128 = true))
    (c616 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 69 = true))
    (c560 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    : ¬ (z 129 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 68 = true) ∨ (z 126 = true) ∨ (z 185 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit128 : (z 128 = true) := by
    simpa [neg1, neg0] using c668
  have unit71 : ¬ (z 71 = true) := by
    simpa [neg4, neg1, neg0] using c672
  have unit70 : (z 70 = true) := by
    simpa [neg3, neg1, unit128] using c620
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit71, unit70, neg1] using c616
  simpa [unit69, neg2, unit70] using c560

theorem derive57_3332 (z : ℕ → Bool)
    (c2618 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2622 : (z 224 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c2665 : (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 112 = true))
    (c2710 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    : ¬ (z 166 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true) ∨ (z 224 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit167 : (z 167 = true) := by
    simpa [neg0, neg2] using c2618
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg4, neg0, neg2] using c2622
  have unit111 : (z 111 = true) := by
    simpa [neg3, neg2, unit167] using c2671
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit110, unit111, neg2] using c2665
  simpa [unit112, unit111, neg1] using c2710

theorem derive57_3333 (z : ℕ → Bool)
    (c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2471 : (z 107 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c2615 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 111 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true))
    (c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true))
    (c2365 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 106 = true))
    (c2315 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 105 = true))
    (c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2217 : (z 159 = true) ∨ (z 158 = true) ∨ (z 160 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2122 : (z 214 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2171 : (z 101 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c2210 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 103 = true))
    (c2165 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 102 = true))
    : ¬ (z 167 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 156 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 218 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit111 : (z 111 = true) := by
    simpa [neg11, neg10, neg0] using c2671
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg9, neg0] using c2568
  have unit110 : (z 110 = true) := by
    simpa [neg9, neg0, neg10] using c2620
  have unit107 : (z 107 = true) := by
    simpa [unit165, neg2, neg4] using c2471
  have unit109 : (z 109 = true) := by
    simpa [unit110, neg0, unit111] using c2615
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit109] using c2510
  have unit106 : (z 106 = true) := by
    simpa [unit107, neg2, unit108] using c2465
  have unit105 : (z 105 = true) := by
    simpa [unit106, neg4, unit107] using c2415
  have unit104 : (z 104 = true) := by
    simpa [unit105, neg3, unit106] using c2365
  have unit103 : (z 103 = true) := by
    simpa [unit104, neg1, unit105] using c2315
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg8, unit104, neg3] using c2322
  have unit158 : (z 158 = true) := by
    simpa [neg6, unit160] using c2217
  have unit157 : (z 157 = true) := by
    simpa [neg5, unit158] using c2118
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg7, neg5, unit158] using c2122
  have unit101 : (z 101 = true) := by
    simpa [neg6, unit158, unit157] using c2171
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit103] using c2210
  simpa [unit100, unit101, unit158, unit102] using c2165

theorem derive57_3334 (z : ℕ → Bool)
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2234 : (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 274 = true))
    (c2185 : (z 329 = true) ∨ (z 271 = true) ∨ (z 273 = true) ∨ ¬ (z 215 = true))
    (c2336 : (z 218 = true) ∨ (z 274 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 276 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2227 : (z 273 = true) ∨ (z 215 = true) ∨ (z 217 = true) ∨ ¬ (z 159 = true))
    (c2384 : (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 277 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2485 : (z 335 = true) ∨ (z 277 = true) ∨ (z 279 = true) ∨ ¬ (z 221 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2378 : (z 162 = true) ∨ (z 218 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 220 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c3333 : ¬ (z 167 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 156 = true) ∨ (z 159 = true) ∨ (z 214 = true) ∨ (z 218 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ (z 169 = true))
    (c2669 : (z 225 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2515 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 109 = true))
    (c2609 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    : (z 273 = true) ∨ ¬ (z 275 = true) ∨ (z 329 = true) ∨ ¬ (z 212 = true) ∨ (z 218 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 219 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit217 : ¬ (z 217 = true) := by
    simpa [neg4, neg7] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, neg4] using c2275
  have unit274 : ¬ (z 274 = true) := by
    simpa [neg0, neg6] using c2234
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg2, neg5, neg0] using c2185
  have unit276 : ¬ (z 276 = true) := by
    simpa [neg4, unit274, neg1] using c2336
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg0, unit215, unit217] using c2227
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit276, neg1] using c2384
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit156 : (z 156 = true) := by
    simpa [unit214, unit213, neg3] using c2079
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg15, unit277, neg16] using c2485
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg8] using c2475
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, neg7] using c2429
  have unit162 : (z 162 = true) := by
    simpa [neg4, neg7, unit220] using c2378
  have unit164 : (z 164 = true) := by
    simpa [neg11, unit163, neg12, neg8, neg14] using c2890
  have unit161 : (z 161 = true) := by
    simpa [unit162, neg7, unit163] using c2373
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit161, unit164, unit162, unit163, unit156, unit159, unit214, neg4, neg9, neg10, neg13] using c3333
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg12, unit167, neg13] using c2669
  have unit165 : (z 165 = true) := by
    simpa [neg9, unit167] using c2567
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit221, unit163, unit165] using c2472
  have unit108 : (z 108 = true) := by
    simpa [neg9, unit165, unit164] using c2521
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit165] using c2515
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit111] using c2609
  simpa [unit109, unit108, unit110] using c2560

theorem derive57_3336 (z : ℕ → Bool)
    (c2669 : (z 225 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 111 = true))
    (c2567 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c2472 : (z 221 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2521 : (z 108 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c2515 : (z 107 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 109 = true))
    (c2609 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c2560 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    : (z 167 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 166 = true) ∨ (z 225 = true) ∨ (z 169 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg5, neg0, neg6] using c2669
  have unit165 : (z 165 = true) := by
    simpa [neg4, neg0] using c2567
  have unit107 : ¬ (z 107 = true) := by
    simpa [neg3, neg2, unit165] using c2472
  have unit108 : (z 108 = true) := by
    simpa [neg4, unit165, neg1] using c2521
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit107, unit108, unit165] using c2515
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit111] using c2609
  simpa [unit109, unit108, unit110] using c2560

theorem derive57_3337 (z : ℕ → Bool)
    (c878 : (z 132 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c820 : (z 74 = true) ∨ (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 132 = true))
    (c874 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 131 = true))
    (c760 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c816 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 73 = true))
    (c924 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 132 = true))
    (c930 : (z 247 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c866 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 74 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c976 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c916 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 75 = true))
    (c1034 : (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 250 = true))
    (c1025 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c966 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 76 = true))
    (c1083 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c1094 : (z 250 = true) ∨ (z 306 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 308 = true))
    (c1022 : (z 192 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1142 : (z 308 = true) ∨ ¬ (z 307 = true) ∨ ¬ (z 309 = true))
    (c1078 : (z 136 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1191 : (z 309 = true) ∨ (z 308 = true) ∨ (z 310 = true))
    (c1136 : (z 194 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    (c1292 : (z 311 = true) ∨ ¬ (z 310 = true) ∨ ¬ (z 312 = true))
    (c1184 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3299 : ¬ (z 311 = true) ∨ (z 308 = true) ∨ (z 252 = true) ∨ (z 253 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit132 : (z 132 = true) := by
    simpa [neg10, neg5, neg0] using c878
  have unit74 : (z 74 = true) := by
    simpa [neg4, neg2, unit132] using c820
  have unit133 : (z 133 = true) := by
    simpa [unit132, neg5, neg2] using c874
  have unit73 : (z 73 = true) := by
    simpa [neg3, unit74] using c760
  have unit75 : (z 75 = true) := by
    simpa [unit74, neg2, unit73] using c816
  have unit134 : (z 134 = true) := by
    simpa [unit133, neg0, unit132] using c924
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg9, unit133, neg5] using c930
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit132, unit74] using c866
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg9, neg8] using c986
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, neg0] using c976
  have unit77 : (z 77 = true) := by
    simpa [unit76, unit133, unit75] using c916
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg8] using c1034
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit191] using c1025
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit134, unit76] using c966
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg7, neg6] using c1094
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit192, unit78, unit134] using c1022
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg6] using c1142
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit136, unit192, unit193] using c1078
  have unit310 : (z 310 = true) := by
    simpa [unit309, unit308] using c1191
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit194, unit250, unit251] using c1136
  have unit311 : (z 311 = true) := by
    simpa [unit310, neg1] using c1292
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c1184
  simpa [unit311, unit308, unit252, unit253] using c3299

theorem derive57_3338 (z : ℕ → Bool)
    (c3337 : ¬ (z 190 = true) ∨ ¬ (z 312 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) ∨ (z 188 = true))
    (c926 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c986 : (z 191 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c975 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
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
    : ¬ (z 312 = true) ∨ ¬ (z 131 = true) ∨ (z 188 = true) ∨ ¬ (z 72 = true) ∨ (z 130 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 307 = true) ∨ (z 306 = true) ∨ ¬ (z 248 = true) ∨ (z 247 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit190 : ¬ (z 190 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg2] using c3337
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit190, neg5] using c926
  have unit249 : ¬ (z 249 = true) := by
    simpa [unit191, neg9, neg8] using c986
  have unit192 : (z 192 = true) := by
    simpa [unit191, unit190] using c975
  have unit250 : ¬ (z 250 = true) := by
    simpa [unit249, neg8] using c1034
  have unit251 : (z 251 = true) := by
    simpa [unit250, unit249] using c1083
  have unit308 : ¬ (z 308 = true) := by
    simpa [unit250, neg7, neg6] using c1094
  have unit309 : ¬ (z 309 = true) := by
    simpa [unit308, neg6] using c1142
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
  simpa [unit193, unit192, unit194] using c1076

theorem derive57_3339 (z : ℕ → Bool)
    (c1076 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1080 : (z 250 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1028 : (z 135 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1024 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 134 = true))
    : ¬ (z 194 = true) ∨ ¬ (z 134 = true) ∨ (z 250 = true) ∨ ¬ (z 192 = true) ∨ (z 191 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit193 : (z 193 = true) := by
    simpa [neg3, neg0] using c1076
  have unit136 : ¬ (z 136 = true) := by
    simpa [neg2, neg3, neg0] using c1080
  have unit135 : (z 135 = true) := by
    simpa [neg4, neg3, unit193] using c1028
  simpa [unit136, unit135, neg3, neg1] using c1024

theorem derive57_3341 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c3336 : (z 167 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 166 = true) ∨ (z 225 = true) ∨ (z 169 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2471 : (z 107 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c2615 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 111 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2365 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 106 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2315 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 105 = true))
    (c2272 : (z 217 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c3334 : (z 273 = true) ∨ ¬ (z 275 = true) ∨ (z 329 = true) ∨ ¬ (z 212 = true) ∨ (z 218 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 219 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    : ¬ (z 219 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit278 : (z 278 = true) := by
    simpa [neg13, neg11] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg5, neg8] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg13, unit278] using c2487
  have unit275 : (z 275 = true) := by
    simpa [neg4, unit277] using c2383
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg5] using c2475
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, neg0] using c2429
  have unit164 : (z 164 = true) := by
    simpa [neg8, unit163, neg9, neg5, neg11] using c2890
  have unit167 : (z 167 = true) := by
    simpa [unit164, unit163, unit221, neg6, neg9, neg10] using c3336
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit220, unit164] using c2423
  have unit111 : (z 111 = true) := by
    simpa [neg10, neg7, unit167] using c2671
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg6, unit167] using c2568
  have unit110 : (z 110 = true) := by
    simpa [neg6, unit167, neg7] using c2620
  have unit161 : (z 161 = true) := by
    simpa [unit162, neg0, unit163] using c2373
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg4, unit162, unit220] using c2380
  have unit107 : (z 107 = true) := by
    simpa [unit165, unit164, unit163] using c2471
  have unit109 : (z 109 = true) := by
    simpa [unit110, unit167, unit111] using c2615
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, neg0] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg4, unit275] using c2337
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit109] using c2510
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit164, unit108] using c2465
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg3, neg2] using c2245
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit163, unit107] using c2415
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, neg2] using c2192
  have unit104 : (z 104 = true) := by
    simpa [unit105, unit162, unit106] using c2365
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit103 : (z 103 = true) := by
    simpa [unit104, unit161, unit105] using c2315
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit217, unit103, unit161] using c2272
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit159, unit217, unit216] using c2229
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit273, unit275, unit329, unit218, unit271, unit272, neg0, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c3334
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : (z 320 = true) := by
    simpa [neg1, unit321] using c1742
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit321, unit320] using c1795
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit322, unit264, unit266] using c1838
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit266] using c1834
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit266, unit210] using c1881
  simpa [unit209, unit267, unit266, unit265] using c1887

theorem derive57_3343 (z : ℕ → Bool)
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2277 : (z 274 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 160 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2883 : ¬ (z 212 = true) ∨ (z 160 = true) ∨ ¬ (z 214 = true) ∨ (z 270 = true) ∨ (z 215 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1926 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    : (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 319 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit272 : (z 272 = true) := by
    simpa [neg3, neg4] using c2233
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg4, neg0, neg6] using c2277
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg0, neg5] using c2226
  have unit214 : (z 214 = true) := by
    simpa [unit215, neg0] using c2175
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, neg3, unit272] using c2187
  have unit270 : ¬ (z 270 = true) := by
    simpa [neg2, unit214, unit272] using c2138
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, neg2, neg1] using c2095
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit160, unit214, unit270, unit215] using c2883
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, neg1] using c2042
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : (z 320 = true) := by
    simpa [neg7, unit321] using c1742
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit321, unit320] using c1795
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit322, unit264, unit266] using c1838
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit266] using c1834
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit266, unit265] using c1887
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit208, unit209, unit266] using c1881
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit212] using c1975
  simpa [unit210, unit209, unit211] using c1926

theorem derive57_3344 (z : ℕ → Bool)
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1841 : (z 322 = true) ∨ (z 321 = true) ∨ (z 323 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1838 : (z 322 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1881 : (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 319 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, neg4, neg3] using c2037
  have unit211 : ¬ (z 211 = true) := by
    simpa [neg0, neg5] using c2026
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, neg3] using c1984
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg0] using c1975
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg2, neg1] using c1945
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, neg1] using c1892
  have unit321 : (z 321 = true) := by
    simpa [unit322, unit323] using c1841
  have unit320 : (z 320 = true) := by
    simpa [neg6, unit321] using c1742
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit321, unit320] using c1795
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit322, unit264, unit266] using c1838
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit266] using c1834
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit266, unit210] using c1881
  simpa [unit209, unit267, unit266, unit265] using c1887

theorem derive57_3345 (z : ℕ → Bool)
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2228 : (z 159 = true) ∨ (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 217 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3344 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 319 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2031 : (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 213 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c1988 : (z 325 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c1843 : (z 343 = true) ∨ (z 321 = true) ∨ (z 323 = true) ∨ ¬ (z 265 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1742 : (z 320 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 321 = true))
    (c1880 : (z 266 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1795 : (z 264 = true) ∨ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 320 = true))
    (c1837 : (z 208 = true) ∨ (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 264 = true))
    : (z 215 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ ¬ (z 272 = true) ∨ (z 273 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 319 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg0, neg2] using c2176
  have unit271 : ¬ (z 271 = true) := by
    simpa [neg0, neg6, neg5] using c2187
  have unit159 : (z 159 = true) := by
    simpa [neg0, neg2, neg7] using c2228
  have unit213 : (z 213 = true) := by
    simpa [unit214, neg0] using c2125
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, neg5] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit158 : (z 158 = true) := by
    simpa [unit159, neg2, neg1] using c2223
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, neg4, neg3] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, neg3] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit212 : (z 212 = true) := by
    simpa [unit324, unit325, unit269, unit270, unit213, neg8] using c3344
  have unit156 : (z 156 = true) := by
    simpa [unit214, unit213, unit212] using c2079
  have unit211 : (z 211 = true) := by
    simpa [unit212, unit269, unit213] using c2031
  have unit268 : (z 268 = true) := by
    simpa [unit326, unit270, unit212] using c2035
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit158] using c2118
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit268, unit212] using c1981
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit325, unit211, unit269] using c1988
  have unit155 : (z 155 = true) := by
    simpa [unit156, unit213, unit157] using c2073
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, unit268] using c1934
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit154 : (z 154 = true) := by
    simpa [unit155, unit212, unit156] using c2023
  have unit265 : (z 265 = true) := by
    simpa [unit266, unit267] using c1883
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit153 : (z 153 = true) := by
    simpa [unit154, unit211, unit155] using c1973
  have unit321 : (z 321 = true) := by
    simpa [neg9, unit323, unit265] using c1843
  have unit152 : (z 152 = true) := by
    simpa [unit153, unit210, unit154] using c1923
  have unit320 : (z 320 = true) := by
    simpa [neg8, unit321] using c1742
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit266, unit152, unit210] using c1880
  have unit264 : (z 264 = true) := by
    simpa [unit322, unit321, unit320] using c1795
  simpa [unit208, unit266, unit265, unit264] using c1837

theorem derive57_3346 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c3341 : ¬ (z 219 = true) ∨ ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c3343 : (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ (z 273 = true) ∨ (z 274 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 319 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c3345 : (z 215 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 327 = true) ∨ (z 328 = true) ∨ ¬ (z 272 = true) ∨ (z 273 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 319 = true) ∨ (z 343 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit278 : (z 278 = true) := by
    simpa [neg12, neg10] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg4, neg7] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg12, unit278] using c2487
  have unit275 : (z 275 = true) := by
    simpa [neg3, unit277] using c2383
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg4] using c2475
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12] using c3341
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit277, unit219, unit221] using c2427
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg3, unit275] using c2337
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg2, unit217, unit275] using c2288
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg2, neg1] using c2245
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, neg1] using c2192
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit216 : (z 216 = true) := by
    simpa [unit327, unit328, unit273, unit274, unit217, unit218, neg0] using c3343
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit215 : (z 215 = true) := by
    simpa [unit160, unit216, unit327, unit328, unit272, unit273, unit217, neg0, neg13] using c3345
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit273, unit215, unit217] using c2230
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit217] using c2273
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit163] using c2367
  simpa [unit161, unit160, unit162] using c2318

theorem derive57_3347 (z : ℕ → Bool)
    (c1592 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ ¬ (z 318 = true))
    (c1641 : (z 318 = true) ∨ (z 317 = true) ∨ (z 319 = true))
    : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit318 : ¬ (z 318 = true) := by
    simpa [neg0, neg1] using c1592
  simpa [unit318, neg0, neg2] using c1641

theorem derive57_3348 (z : ℕ → Bool)
    (c2427 : (z 277 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 163 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2226 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2230 : (z 273 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2273 : (z 159 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 161 = true))
    (c2367 : (z 162 = true) ∨ (z 161 = true) ∨ (z 163 = true))
    (c2318 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    : (z 219 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 277 = true) ∨ ¬ (z 220 = true) ∨ (z 221 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg4, neg0, neg6] using c2427
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg0, neg5] using c2376
  have unit217 : (z 217 = true) := by
    simpa [unit218, neg0] using c2325
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg3, unit217, neg2] using c2288
  have unit216 : (z 216 = true) := by
    simpa [neg1, unit217] using c2226
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit273, neg1, unit217] using c2230
  have unit160 : (z 160 = true) := by
    simpa [unit218, unit217, unit216] using c2279
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit159, unit160, unit217] using c2273
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit163] using c2367
  simpa [unit161, unit160, unit162] using c2318

theorem derive57_3349 (z : ℕ → Bool)
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c3348 : (z 219 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 277 = true) ∨ ¬ (z 220 = true) ∨ (z 221 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c3336 : (z 167 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true) ∨ (z 221 = true) ∨ (z 166 = true) ∨ (z 225 = true) ∨ (z 169 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2671 : (z 111 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c2568 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c2620 : (z 110 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c2373 : (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 163 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2471 : (z 107 = true) ∨ (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 163 = true))
    (c2615 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 111 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2510 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c2229 : (z 159 = true) ∨ (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 215 = true))
    (c2465 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 108 = true))
    (c2268 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2415 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 107 = true))
    (c2322 : (z 218 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 162 = true))
    (c2365 : (z 104 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 106 = true))
    : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit275 : (z 275 = true) := by
    simpa [neg2, neg3] using c2383
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg4, neg7] using c2526
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg4] using c2475
  have unit219 : (z 219 = true) := by
    simpa [neg0, unit275, neg1, neg3, unit220, unit221] using c3348
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, unit219] using c2429
  have unit164 : (z 164 = true) := by
    simpa [neg7, unit163, neg8, neg4, neg10] using c2890
  have unit167 : (z 167 = true) := by
    simpa [unit164, unit163, unit221, neg5, neg8, neg9] using c3336
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit220, unit164] using c2423
  have unit111 : (z 111 = true) := by
    simpa [neg9, neg6, unit167] using c2671
  have unit165 : ¬ (z 165 = true) := by
    simpa [neg5, unit167] using c2568
  have unit110 : (z 110 = true) := by
    simpa [neg5, unit167, neg6] using c2620
  have unit161 : (z 161 = true) := by
    simpa [unit162, unit219, unit163] using c2373
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg2, unit162, unit220] using c2380
  have unit107 : (z 107 = true) := by
    simpa [unit165, unit164, unit163] using c2471
  have unit109 : (z 109 = true) := by
    simpa [unit110, unit167, unit111] using c2615
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, unit219] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit109] using c2510
  have unit159 : (z 159 = true) := by
    simpa [unit217, unit216, neg0] using c2229
  have unit106 : (z 106 = true) := by
    simpa [unit107, unit164, unit108] using c2465
  have unit160 : (z 160 = true) := by
    simpa [unit159, unit161] using c2268
  have unit105 : (z 105 = true) := by
    simpa [unit106, unit163, unit107] using c2415
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit218, unit160, unit162] using c2322
  simpa [unit104, unit105, unit162, unit106] using c2365

theorem derive57_3350 (z : ℕ → Bool)
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1929 : (z 153 = true) ∨ (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 209 = true))
    (c1831 : (z 207 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 209 = true))
    (c1687 : (z 205 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1780 : (z 264 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    (c1767 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c1823 : (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 152 = true))
    (c1868 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    : ¬ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true) ∨ (z 267 = true) ∨ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit209 : (z 209 = true) := by
    simpa [neg4, neg2, neg0] using c1887
  have unit208 : (z 208 = true) := by
    simpa [neg1, neg0, neg2] using c1836
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg1, neg0] using c1784
  have unit153 : (z 153 = true) := by
    simpa [neg5, neg3, unit209] using c1929
  have unit207 : (z 207 = true) := by
    simpa [unit208, neg0, unit209] using c1831
  have unit205 : (z 205 = true) := by
    simpa [unit263, neg6, neg7] using c1687
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c1726
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit263, unit205, unit207] using c1730
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg1, unit206, unit208] using c1780
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit149] using c1767
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit150, unit151, unit208] using c1823
  simpa [unit152, unit151, unit153] using c1868

theorem derive57_3351 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c2429 : (z 163 = true) ∨ (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 219 = true))
    (c2890 : (z 164 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 163 = true) ∨ (z 225 = true) ∨ (z 222 = true) ∨ (z 280 = true))
    (c2423 : (z 162 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 164 = true))
    (c2380 : (z 276 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2326 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2275 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2284 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c3334 : (z 273 = true) ∨ ¬ (z 275 = true) ∨ (z 329 = true) ∨ ¬ (z 212 = true) ∨ (z 218 = true) ∨ (z 271 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 219 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1975 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true) ∨ (z 267 = true) ∨ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1876 : (z 209 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true))
    : ¬ (z 219 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit278 : (z 278 = true) := by
    simpa [neg16, neg14] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg8, neg11] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg16, unit278] using c2487
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg6, neg7, unit277, neg8, neg9, neg10, neg11, neg12, neg13, neg14] using c3349
  have unit275 : (z 275 = true) := by
    simpa [neg7, unit277] using c2383
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg8] using c2475
  have unit163 : (z 163 = true) := by
    simpa [unit221, unit220, neg0] using c2429
  have unit164 : (z 164 = true) := by
    simpa [neg11, unit163, neg12, neg8, neg14] using c2890
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit220, unit164] using c2423
  have unit218 : ¬ (z 218 = true) := by
    simpa [neg7, unit162, unit220] using c2380
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit218, neg0] using c2326
  have unit216 : (z 216 = true) := by
    simpa [unit217, unit218] using c2275
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg7, unit275] using c2337
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit215, unit216] using c2176
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit274, unit275] using c2284
  have unit213 : (z 213 = true) := by
    simpa [unit214, unit215] using c2125
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg6, neg5] using c2245
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, neg5] using c2192
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit273, unit275, unit329, unit218, unit271, unit272, neg0, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16] using c3334
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit212, unit270, unit269] using c2037
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit212, unit213] using c2026
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit210 : (z 210 = true) := by
    simpa [unit211, unit212] using c1975
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, unit325, unit324] using c1945
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, unit324] using c1892
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg17, neg2, unit322] using c1793
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit264, unit266, unit210, unit267, unit211, neg1, neg3] using c3350
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, unit265, unit267] using c1885
  have unit263 : (z 263 = true) := by
    simpa [unit264, unit265] using c1783
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit209, unit210] using c1876
  have unit206 : (z 206 = true) := by
    simpa [unit264, unit263, neg1] using c1737
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg4, neg3, unit263] using c1688
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  simpa [unit205, unit206, unit263, unit207] using c1731

theorem derive57_3352 (z : ℕ → Bool)
    (c1885 : (z 323 = true) ∨ (z 265 = true) ∨ (z 267 = true) ∨ ¬ (z 209 = true))
    (c1783 : (z 264 = true) ∨ (z 263 = true) ∨ (z 265 = true))
    (c1737 : (z 206 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c1688 : (z 319 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c1731 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 207 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1776 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 208 = true))
    : (z 265 = true) ∨ (z 264 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 319 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, neg0, neg3] using c1885
  have unit263 : (z 263 = true) := by
    simpa [neg1, neg0] using c1783
  have unit206 : (z 206 = true) := by
    simpa [neg1, unit263, neg4] using c1737
  have unit205 : ¬ (z 205 = true) := by
    simpa [neg6, neg5, unit263] using c1688
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit205, unit206, unit263] using c1731
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit209] using c1825
  simpa [unit207, unit206, unit208] using c1776

theorem derive57_3353 (z : ℕ → Bool)
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2037 : (z 212 = true) ∨ (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true))
    (c1984 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c1933 : (z 267 = true) ∨ (z 266 = true) ∨ (z 268 = true))
    (c1945 : (z 267 = true) ∨ (z 325 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 323 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c3352 : (z 265 = true) ∨ (z 264 = true) ∨ (z 323 = true) ∨ (z 267 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true) ∨ (z 319 = true))
    (c1887 : (z 209 = true) ∨ (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 265 = true))
    (c1836 : (z 208 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c1882 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 208 = true))
    (c3350 : ¬ (z 265 = true) ∨ (z 264 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 210 = true) ∨ (z 267 = true) ∨ (z 211 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c1979 : (z 154 = true) ∨ (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 210 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1973 : (z 153 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 155 = true))
    (c2127 : (z 271 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 157 = true))
    (c2018 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c2067 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit269 : (z 269 = true) := by
    simpa [neg3, neg4] using c2083
  have unit268 : ¬ (z 268 = true) := by
    simpa [neg0, neg3, unit269] using c2037
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit268, unit269] using c1984
  have unit266 : (z 266 = true) := by
    simpa [unit267, unit268] using c1933
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit267, neg2, neg1] using c1945
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, neg1] using c1892
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg10, neg6, unit322] using c1793
  have unit265 : (z 265 = true) := by
    simpa [unit264, unit323, unit267, neg5, neg7, neg9] using c3352
  have unit209 : (z 209 = true) := by
    simpa [unit267, unit266, unit265] using c1887
  have unit208 : (z 208 = true) := by
    simpa [unit264, unit265, unit266] using c1836
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit266, unit208] using c1882
  have unit211 : (z 211 = true) := by
    simpa [unit265, unit264, unit266, unit210, unit267, neg5, neg7] using c3350
  have unit154 : (z 154 = true) := by
    simpa [neg0, unit211, unit210] using c1979
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg0, unit211] using c2026
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit267, unit209, unit211] using c1930
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit153, unit154, unit211] using c1973
  have unit157 : ¬ (z 157 = true) := by
    simpa [neg4, unit213, neg8] using c2127
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c2018
  simpa [unit156, unit155, unit157] using c2067

theorem derive57_3354 (z : ℕ → Bool)
    (c1878 : (z 152 = true) ∨ (z 208 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 210 = true))
    (c1930 : (z 267 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c1918 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 154 = true))
    (c1967 : (z 154 = true) ∨ (z 153 = true) ∨ (z 155 = true))
    (c2023 : (z 154 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 156 = true))
    (c2068 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 157 = true))
    (c2079 : (z 156 = true) ∨ (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 212 = true))
    (c2129 : (z 157 = true) ∨ (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 213 = true))
    : ¬ (z 209 = true) ∨ (z 208 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 212 = true) ∨ (z 215 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit152 : (z 152 = true) := by
    simpa [neg1, neg0, neg3] using c1878
  have unit153 : ¬ (z 153 = true) := by
    simpa [neg5, neg0, neg4] using c1930
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit153, unit152] using c1918
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit153] using c1967
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit154, unit155, neg6] using c2023
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit156, unit155] using c2068
  have unit214 : (z 214 = true) := by
    simpa [unit156, neg2, neg6] using c2079
  simpa [unit157, neg7, unit214, neg2] using c2129

theorem derive57_3355 (z : ℕ → Bool)
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1986 : (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c2032 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 211 = true))
    (c1835 : (z 322 = true) ∨ (z 264 = true) ∨ (z 266 = true) ∨ ¬ (z 208 = true))
    (c1784 : (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c1687 : (z 205 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c3354 : ¬ (z 209 = true) ∨ (z 208 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true) ∨ (z 267 = true) ∨ ¬ (z 212 = true) ∨ (z 215 = true))
    (c1928 : (z 153 = true) ∨ (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 211 = true))
    (c1825 : (z 208 = true) ∨ (z 207 = true) ∨ (z 209 = true))
    (c1726 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1730 : (z 263 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c1779 : (z 150 = true) ∨ (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 206 = true))
    (c1773 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 151 = true))
    (c1818 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c1923 : (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 154 = true))
    (c1968 : (z 154 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 155 = true))
    (c2017 : (z 155 = true) ∨ (z 154 = true) ∨ (z 156 = true))
    (c2073 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 157 = true))
    (c2080 : (z 270 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c2118 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c2175 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c2167 : (z 158 = true) ∨ (z 157 = true) ∨ (z 159 = true))
    (c2279 : (z 160 = true) ∨ (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 216 = true))
    (c2223 : (z 158 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 160 = true))
    : ¬ (z 265 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit323 : ¬ (z 323 = true) := by
    simpa [neg15, neg0, neg9] using c1846
  have unit267 : ¬ (z 267 = true) := by
    simpa [neg14, unit323, neg4] using c1943
  have unit322 : ¬ (z 322 = true) := by
    simpa [unit323, neg3] using c1892
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit267, neg1] using c1934
  have unit211 : (z 211 = true) := by
    simpa [unit267, neg1, neg5] using c1986
  have unit264 : ¬ (z 264 = true) := by
    simpa [neg14, neg11, unit322] using c1793
  have unit210 : (z 210 = true) := by
    simpa [unit211, neg1, neg2] using c1981
  have unit213 : (z 213 = true) := by
    simpa [neg2, neg5, unit211] using c2032
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit322, unit264, unit266] using c1835
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit264, neg0] using c1784
  have unit205 : (z 205 = true) := by
    simpa [unit263, neg10, neg12] using c1687
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit213, unit210, unit211, unit267, neg2, neg13] using c3354
  have unit153 : (z 153 = true) := by
    simpa [unit209, unit210, unit211] using c1928
  have unit207 : (z 207 = true) := by
    simpa [unit208, unit209] using c1825
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c1726
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit263, unit205, unit207] using c1730
  have unit150 : (z 150 = true) := by
    simpa [unit208, unit207, unit206] using c1779
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit149, unit150, unit207] using c1773
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c1818
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit152, unit153, unit210] using c1923
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit154, unit153] using c1968
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit154] using c2017
  have unit157 : ¬ (z 157 = true) := by
    simpa [unit155, unit156, unit213] using c2073
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg6, unit156, neg2] using c2080
  have unit158 : ¬ (z 158 = true) := by
    simpa [unit157, unit156] using c2118
  have unit216 : (z 216 = true) := by
    simpa [neg13, unit214] using c2175
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit157] using c2167
  have unit160 : (z 160 = true) := by
    simpa [neg8, neg7, unit216] using c2279
  simpa [unit158, unit159, unit216, unit160] using c2223

theorem derive57_3356 (z : ℕ → Bool)
    (c1794 : (z 264 = true) ∨ (z 320 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 322 = true))
    (c1833 : (z 265 = true) ∨ (z 264 = true) ∨ (z 266 = true))
    (c1897 : (z 322 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 324 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1943 : (z 345 = true) ∨ (z 323 = true) ∨ (z 325 = true) ∨ ¬ (z 267 = true))
    : (z 264 = true) ∨ (z 265 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 321 = true) ∨ (z 320 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit322 : ¬ (z 322 = true) := by
    simpa [neg0, neg6, neg5] using c1794
  have unit266 : (z 266 = true) := by
    simpa [neg1, neg0] using c1833
  have unit323 : ¬ (z 323 = true) := by
    simpa [unit322, neg7, neg3] using c1897
  have unit267 : (z 267 = true) := by
    simpa [unit266, neg2] using c1934
  simpa [neg8, unit323, neg4, unit267] using c1943

theorem derive57_3357 (z : ℕ → Bool)
    (c2533 : (z 279 = true) ∨ (z 278 = true) ∨ (z 280 = true))
    (c2526 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c2487 : (z 221 = true) ∨ (z 279 = true) ∨ ¬ (z 278 = true) ∨ ¬ (z 277 = true))
    (c3349 : ¬ (z 215 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 277 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true))
    (c3346 : ¬ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 343 = true))
    (c2383 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c2475 : (z 221 = true) ∨ (z 220 = true) ∨ (z 222 = true))
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1391 : (z 313 = true) ∨ (z 312 = true) ∨ (z 314 = true))
    (c1442 : (z 314 = true) ∨ ¬ (z 313 = true) ∨ ¬ (z 315 = true))
    (c1491 : (z 315 = true) ∨ (z 314 = true) ∨ (z 316 = true))
    (c3347 : (z 317 = true) ∨ ¬ (z 316 = true) ∨ (z 319 = true))
    (c3188 : (z 315 = true) ∨ ¬ (z 317 = true) ∨ (z 314 = true) ∨ (z 259 = true))
    (c1598 : (z 318 = true) ∨ ¬ (z 317 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 316 = true))
    (c1645 : (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 317 = true))
    (c1692 : (z 319 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 320 = true))
    (c1584 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c1640 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 318 = true) ∨ ¬ (z 260 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c3351 : ¬ (z 219 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 319 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true))
    (c2376 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c2325 : (z 218 = true) ∨ (z 217 = true) ∨ (z 219 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2288 : (z 331 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2245 : (z 273 = true) ∨ (z 331 = true) ∨ ¬ (z 330 = true) ∨ ¬ (z 329 = true))
    (c2187 : (z 215 = true) ∨ (z 273 = true) ∨ ¬ (z 272 = true) ∨ ¬ (z 271 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2134 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2083 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c2141 : (z 328 = true) ∨ (z 327 = true) ∨ (z 329 = true))
    (c2095 : (z 270 = true) ∨ (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 326 = true))
    (c2042 : (z 326 = true) ∨ ¬ (z 325 = true) ∨ ¬ (z 327 = true))
    (c1991 : (z 325 = true) ∨ (z 324 = true) ∨ (z 326 = true))
    (c3353 : (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ (z 270 = true) ∨ (z 271 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ (z 345 = true))
    (c2035 : (z 326 = true) ∨ (z 268 = true) ∨ (z 270 = true) ∨ ¬ (z 212 = true))
    (c3355 : ¬ (z 265 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 269 = true) ∨ (z 270 = true) ∨ ¬ (z 217 = true) ∨ (z 218 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 262 = true) ∨ (z 320 = true) ∨ ¬ (z 261 = true) ∨ (z 215 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c3356 : (z 264 = true) ∨ (z 265 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 324 = true) ∨ (z 325 = true) ∨ ¬ (z 321 = true) ∨ (z 320 = true) ∨ ¬ (z 344 = true) ∨ (z 345 = true))
    (c1734 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c1790 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 263 = true))
    : (z 314 = true) ∨ (z 312 = true) ∨ ¬ (z 330 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 222 = true) ∨ (z 166 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 223 = true) ∨ (z 225 = true) ∨ (z 169 = true) ∨ (z 280 = true) ∨ (z 335 = true) ∨ (z 279 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit278 : (z 278 = true) := by
    simpa [neg13, neg11] using c2533
  have unit221 : ¬ (z 221 = true) := by
    simpa [neg5, neg8] using c2526
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit221, neg13, unit278] using c2487
  have unit215 : ¬ (z 215 = true) := by
    simpa [neg3, neg4, unit277, neg5, neg6, neg7, neg8, neg9, neg10, neg11] using c3349
  have unit319 : ¬ (z 319 = true) := by
    simpa [neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg15] using c3346
  have unit275 : (z 275 = true) := by
    simpa [neg4, unit277] using c2383
  have unit220 : (z 220 = true) := by
    simpa [unit221, neg5] using c2475
  have unit344 : (z 344 = true) := by
    simpa [neg15, neg14] using c45
  have unit313 : (z 313 = true) := by
    simpa [neg1, neg0] using c1391
  have unit315 : ¬ (z 315 = true) := by
    simpa [neg0, unit313] using c1442
  have unit316 : (z 316 = true) := by
    simpa [unit315, neg0] using c1491
  have unit317 : (z 317 = true) := by
    simpa [unit316, unit319] using c3347
  have unit259 : (z 259 = true) := by
    simpa [unit315, unit317, neg0] using c3188
  have unit318 : (z 318 = true) := by
    simpa [unit317, unit344, unit316] using c1598
  have unit261 : (z 261 = true) := by
    simpa [unit319, unit318, unit317] using c1645
  have unit320 : ¬ (z 320 = true) := by
    simpa [unit319, unit318] using c1692
  have unit260 : (z 260 = true) := by
    simpa [unit259, unit261] using c1584
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit318, unit260] using c1640
  have unit321 : (z 321 = true) := by
    simpa [unit320, unit319] using c1741
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit262, unit320, unit261, unit319, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14] using c3351
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit219, unit220] using c2376
  have unit217 : (z 217 = true) := by
    simpa [unit218, unit219] using c2325
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit218, neg4, unit275] using c2337
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg3, unit217, unit275] using c2288
  have unit272 : (z 272 = true) := by
    simpa [unit273, unit274] using c2233
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit273, neg3, neg2] using c2245
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit215, unit273, unit272] using c2187
  have unit328 : ¬ (z 328 = true) := by
    simpa [unit329, neg2] using c2192
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit271, unit272] using c2134
  have unit269 : (z 269 = true) := by
    simpa [unit270, unit271] using c2083
  have unit327 : (z 327 = true) := by
    simpa [unit328, unit329] using c2141
  have unit326 : ¬ (z 326 = true) := by
    simpa [unit270, unit328, unit327] using c2095
  have unit325 : ¬ (z 325 = true) := by
    simpa [unit326, unit327] using c2042
  have unit324 : (z 324 = true) := by
    simpa [unit325, unit326] using c1991
  have unit212 : (z 212 = true) := by
    simpa [unit324, unit325, unit270, unit271, unit262, unit320, unit261, unit215, unit319, neg14] using c3353
  have unit268 : (z 268 = true) := by
    simpa [unit326, unit270, unit212] using c2035
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit268, unit212, unit324, unit325, unit269, unit270, unit217, unit218, unit321, unit262, unit320, unit261, unit215, neg14, neg15] using c3355
  have unit264 : (z 264 = true) := by
    simpa [unit265, unit268, unit324, unit325, unit321, unit320, unit344, neg14] using c3356
  have unit263 : (z 263 = true) := by
    simpa [unit262, unit264] using c1734
  simpa [unit265, unit264, unit321, unit263] using c1790

theorem derive57_3358 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1846 : (z 343 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 323 = true))
    (c1840 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 264 = true))
    (c1892 : (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 324 = true))
    (c1934 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1941 : (z 324 = true) ∨ (z 323 = true) ∨ (z 325 = true))
    (c1993 : (z 343 = true) ∨ (z 324 = true) ∨ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1938 : (z 324 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 268 = true))
    (c1888 : (z 323 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2048 : (z 327 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 325 = true))
    (c2040 : (z 270 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 268 = true))
    (c1925 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c2096 : (z 345 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 326 = true) ∨ ¬ (z 328 = true))
    (c1981 : (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 212 = true))
    (c2026 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2142 : (z 328 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    (c2125 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c2243 : (z 345 = true) ∨ (z 329 = true) ∨ (z 331 = true) ∨ ¬ (z 273 = true))
    (c2176 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c2138 : (z 328 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c2225 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c2233 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c2337 : (z 218 = true) ∨ (z 276 = true) ∨ ¬ (z 275 = true) ∨ ¬ (z 274 = true))
    (c2281 : (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 218 = true))
    : ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit344 : (z 344 = true) := by
    simpa [neg11, neg10] using c45
  have unit323 : ¬ (z 323 = true) := by
    simpa [neg11, neg0, neg2] using c1846
  have unit266 : (z 266 = true) := by
    simpa [neg0, neg1, neg3] using c1840
  have unit324 : ¬ (z 324 = true) := by
    simpa [unit323, neg1] using c1892
  have unit267 : (z 267 = true) := by
    simpa [unit266, neg5] using c1934
  have unit325 : (z 325 = true) := by
    simpa [unit324, unit323] using c1941
  have unit326 : (z 326 = true) := by
    simpa [neg11, unit324, neg5] using c1993
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit324, unit266, neg5] using c1938
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit323, neg0, unit267] using c1888
  have unit327 : (z 327 = true) := by
    simpa [unit326, unit344, unit325] using c2048
  have unit270 : (z 270 = true) := by
    simpa [neg4, unit326, neg5] using c2040
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c1925
  have unit328 : ¬ (z 328 = true) := by
    simpa [neg10, unit270, unit326] using c2096
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit210, unit211, neg5] using c1981
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit212, unit211] using c2026
  have unit329 : ¬ (z 329 = true) := by
    simpa [unit328, unit327] using c2142
  have unit214 : (z 214 = true) := by
    simpa [unit213, neg6] using c2125
  have unit273 : ¬ (z 273 = true) := by
    simpa [neg10, unit329, neg8] using c2243
  have unit216 : ¬ (z 216 = true) := by
    simpa [neg6, unit214] using c2176
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit328, unit214, unit270] using c2138
  have unit217 : (z 217 = true) := by
    simpa [unit216, neg6] using c2225
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c2233
  have unit218 : (z 218 = true) := by
    simpa [neg9, neg7, unit274] using c2337
  simpa [unit216, unit217, unit274, unit218] using c2281

theorem derive57_3359 (z : ℕ → Bool)
    (c45 : (z 343 = true) ∨ (z 345 = true) ∨ (z 344 = true))
    (c1741 : (z 320 = true) ∨ (z 319 = true) ∨ (z 321 = true))
    (c1793 : (z 345 = true) ∨ (z 320 = true) ∨ (z 322 = true) ∨ ¬ (z 264 = true))
    (c3358 : ¬ (z 265 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 345 = true) ∨ (z 343 = true))
    (c1834 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1845 : (z 265 = true) ∨ (z 323 = true) ∨ ¬ (z 322 = true) ∨ ¬ (z 321 = true))
    (c1883 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1898 : (z 324 = true) ∨ ¬ (z 323 = true) ∨ ¬ (z 344 = true) ∨ ¬ (z 322 = true))
    (c1939 : (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 324 = true) ∨ ¬ (z 268 = true))
    : (z 320 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 268 = true) ∨ (z 215 = true) ∨ (z 319 = true) ∨ ¬ (z 275 = true) ∨ (z 331 = true) ∨ (z 276 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit344 : (z 344 = true) := by
    simpa [neg10, neg9] using c45
  have unit321 : (z 321 = true) := by
    simpa [neg0, neg5] using c1741
  have unit322 : (z 322 = true) := by
    simpa [neg9, neg0, neg1] using c1793
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit322, unit321, neg1, neg2, neg3, neg4, neg6, neg7, neg8, neg9, neg10] using c3358
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, neg1] using c1834
  have unit323 : (z 323 = true) := by
    simpa [unit265, unit322, unit321] using c1845
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c1883
  have unit324 : (z 324 = true) := by
    simpa [unit323, unit344, unit322] using c1898
  simpa [unit266, unit267, unit324, neg3] using c1939

theorem derive57_3362 (z : ℕ → Bool)
    (c2093 : (z 345 = true) ∨ (z 326 = true) ∨ (z 328 = true) ∨ ¬ (z 270 = true))
    (c2090 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 269 = true))
    (c2192 : (z 329 = true) ∨ ¬ (z 328 = true) ∨ ¬ (z 330 = true))
    (c2146 : (z 343 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 327 = true) ∨ ¬ (z 329 = true))
    : ¬ (z 270 = true) ∨ ¬ (z 327 = true) ∨ (z 326 = true) ∨ ¬ (z 269 = true) ∨ ¬ (z 330 = true) ∨ (z 345 = true) ∨ (z 343 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit328 : (z 328 = true) := by
    simpa [neg5, neg2, neg0] using c2093
  have unit271 : (z 271 = true) := by
    simpa [neg0, neg1, neg3] using c2090
  have unit329 : (z 329 = true) := by
    simpa [unit328, neg4] using c2192
  simpa [neg6, unit271, neg1, unit329] using c2146
