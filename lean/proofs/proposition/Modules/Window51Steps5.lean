import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Notation

/- Unit-propagation derivations for the period-51 window. -/

theorem derive51_3119 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3117 : ¬ (z 305 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3118 : ¬ (z 201 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c3113 : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2674 : ¬ (z 198 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 249 = true) ∨ (z 201 = true) ∨ (z 247 = true) ∨ (z 250 = true) ∨ (z 300 = true))
    (c2280 : (z 250 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 200 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2473 : (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 153 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2174 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 145 = true))
    (c13 : (z 103 = true) ∨ (z 153 = true) ∨ (z 104 = true))
    (c2128 : (z 145 = true) ∨ (z 195 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 197 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c71 : (z 103 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 105 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2024 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 142 = true))
    (c118 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 106 = true))
    (c167 : (z 106 = true) ∨ (z 105 = true) ∨ (z 107 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c223 : (z 106 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 108 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c1993 : (z 307 = true) ∨ (z 294 = true) ∨ (z 296 = true) ∨ ¬ (z 244 = true))
    (c1989 : (z 243 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 245 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c268 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c317 : (z 109 = true) ∨ (z 108 = true) ∨ (z 110 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c276 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1874 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 139 = true))
    (c373 : (z 109 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 111 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c377 : (z 212 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 110 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1828 : (z 139 = true) ∨ (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 191 = true))
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c429 : (z 111 = true) ∨ (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 161 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c433 : (z 213 = true) ∨ (z 212 = true) ∨ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1778 : (z 138 = true) ∨ (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 190 = true))
    (c1724 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 136 = true))
    (c485 : (z 265 = true) ∨ (z 213 = true) ∨ (z 215 = true) ∨ ¬ (z 163 = true))
    (c482 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 162 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1678 : (z 136 = true) ∨ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 188 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c532 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 163 = true))
    (c523 : (z 112 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 114 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1693 : (z 307 = true) ∨ (z 288 = true) ∨ (z 290 = true) ∨ ¬ (z 238 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1628 : (z 135 = true) ∨ (z 185 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 187 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c579 : (z 114 = true) ∨ (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1574 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 133 = true))
    (c633 : (z 217 = true) ∨ (z 216 = true) ∨ (z 218 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c629 : (z 115 = true) ∨ (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 165 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c685 : (z 269 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true))
    (c682 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 166 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1467 : (z 132 = true) ∨ (z 131 = true) ∨ (z 133 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c779 : (z 118 = true) ∨ (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 168 = true))
    (c823 : (z 118 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 120 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c879 : (z 120 = true) ∨ (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 170 = true))
    (c868 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 121 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c929 : (z 121 = true) ∨ (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 171 = true))
    (c917 : (z 121 = true) ∨ (z 120 = true) ∨ (z 122 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c973 : (z 121 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 123 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2989 : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1032 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 173 = true))
    (c1018 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1067 : (z 124 = true) ∨ (z 123 = true) ∨ (z 125 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c1133 : (z 227 = true) ∨ (z 226 = true) ∨ (z 228 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1186 : (z 177 = true) ∨ (z 227 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 229 = true))
    : ¬ (z 200 = true) ∨ ¬ (z 248 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit301 : (z 301 = true) := by
    simpa [neg2, unit308] using c3116
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg3, neg2, unit301] using c2294
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg2, neg3, neg4] using c3117
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg4, unit303, unit305] using c2443
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg4] using c3110
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit257 : (z 257 = true) := by
    simpa [neg4, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg3, unit253, unit302, unit255, unit205, unit306] using c2567
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg2, neg3, neg4] using c3118
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit249 : (z 249 = true) := by
    simpa [neg3, unit251] using c2283
  have unit198 : (z 198 = true) := by
    simpa [neg3, unit249, neg1] using c2237
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg2, unit301] using c2242
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, neg2, neg3, neg4] using c3113
  have unit197 : (z 197 = true) := by
    simpa [unit247, neg1, unit249] using c2186
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg1, unit198] using c2181
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit249, unit197] using c2232
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg1] using c2134
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit204 : (z 204 = true) := by
    simpa [unit254, unit255, unit205] using c2536
  have unit203 : (z 203 = true) := by
    simpa [unit252, unit204, neg3, unit253, unit303] using c2691
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit255, unit203] using c2532
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit205, unit204] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit259, unit157, unit207] using c188
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg4, unit211, unit261] using c346
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit298 : (z 298 = true) := by
    simpa [unit299, neg2] using c2191
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit202 : ¬ (z 202 = true) := by
    simpa [unit201, neg0] using c2376
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit198, neg0, unit249, unit201, unit247, neg3, neg2] using c2674
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg3, unit198, neg0] using c2280
  have unit149 : (z 149 = true) := by
    simpa [unit201, neg0, unit199] using c2329
  have unit152 : (z 152 = true) := by
    simpa [unit202, unit203, unit204] using c2478
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, unit149] using c2268
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit151, unit152, unit203] using c2473
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit103 : ¬ (z 103 = true) := by
    simpa [unit153, unit152] using c2518
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit147, unit146, unit197] using c2174
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit153] using c13
  have unit195 : (z 195 = true) := by
    simpa [unit145, unit196, unit197] using c2128
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit103, unit104, unit155] using c71
  have unit194 : (z 194 = true) := by
    simpa [unit144, unit195, unit196] using c2078
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit144, unit143, unit194] using c2024
  have unit106 : ¬ (z 106 = true) := by
    simpa [unit105, unit104] using c118
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit105] using c167
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit106, unit107, unit158] using c223
  have unit159 : ¬ (z 159 = true) := by
    simpa [unit209, unit107, unit157] using c230
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit294 : (z 294 = true) := by
    simpa [neg4, unit296, unit244] using c1993
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit295, unit245] using c1989
  have unit191 : (z 191 = true) := by
    simpa [unit141, unit192, unit193] using c1928
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit108, unit107] using c268
  have unit110 : (z 110 = true) := by
    simpa [unit109, unit108] using c317
  have unit161 : (z 161 = true) := by
    simpa [unit159, unit158] using c2737
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit159, unit158] using c276
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit294, unit245] using c2897
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, unit295] using c1946
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit141, unit140, unit191] using c1874
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit109, unit110, unit161] using c373
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit263, unit161, unit211] using c388
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit160, unit210, unit211] using c336
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit160, unit110] using c377
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit189 : (z 189 = true) := by
    simpa [unit139, unit190, unit191] using c1828
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit139, unit140] using c1818
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit139] using c1767
  have unit163 : (z 163 = true) := by
    simpa [unit111, unit162, unit161] using c429
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit214 : (z 214 = true) := by
    simpa [unit213, unit212] using c433
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, unit263, unit264] using c444
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit188 : (z 188 = true) := by
    simpa [unit138, unit189, unit190] using c1778
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit138, unit137, unit188] using c1724
  have unit215 : (z 215 = true) := by
    simpa [unit265, unit213, unit163] using c485
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit214, unit162] using c482
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg4, unit214, unit264] using c496
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, unit188] using c1735
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit186 : (z 186 = true) := by
    simpa [unit136, unit187, unit188] using c1678
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, unit164, unit214] using c538
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit215, unit163] using c532
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit112, unit113, unit164] using c523
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit288 : (z 288 = true) := by
    simpa [neg4, unit290, unit238] using c1693
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit185 : (z 185 = true) := by
    simpa [unit135, unit186, unit187] using c1628
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit166 : (z 166 = true) := by
    simpa [unit114, unit165, unit164] using c579
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit289, unit187, unit239] using c1688
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit135, unit134, unit185] using c1574
  have unit218 : (z 218 = true) := by
    simpa [unit217, unit216] using c633
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit167 : (z 167 = true) := by
    simpa [unit115, unit166, unit165] using c629
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit115, unit116, unit167] using c673
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit133, unit134] using c1518
  have unit219 : (z 219 = true) := by
    simpa [unit269, unit217, unit167] using c685
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit218, unit166] using c682
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit169 : (z 169 = true) := by
    simpa [unit117, unit168, unit167] using c729
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit236, unit134, unit186] using c1580
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit133] using c1467
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit170 : (z 170 = true) := by
    simpa [unit118, unit169, unit168] using c779
  have unit120 : ¬ (z 120 = true) := by
    simpa [unit118, unit119, unit170] using c823
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg4, unit220, unit270] using c796
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit172 : (z 172 = true) := by
    simpa [unit120, unit171, unit170] using c879
  have unit121 : ¬ (z 121 = true) := by
    simpa [unit120, unit119] using c868
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit173 : (z 173 = true) := by
    simpa [unit121, unit172, unit171] using c929
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit120] using c917
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit181 : (z 181 = true) := by
    simpa [unit233, unit183, unit131] using c1427
  have unit282 : (z 282 = true) := by
    simpa [neg4, unit284, unit232] using c1393
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit225 : (z 225 = true) := by
    simpa [unit275, unit223, unit173] using c985
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit123 : ¬ (z 123 = true) := by
    simpa [unit121, unit122, unit173] using c973
  have unit231 : (z 231 = true) := by
    simpa [unit283, unit233, unit181] using c1385
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit171, unit223, unit276, unit224] using c2989
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit225, unit173] using c1032
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit123, unit122] using c1018
  have unit281 : (z 281 = true) := by
    simpa [unit309, unit283, unit231] using c1343
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit282, unit232] using c1339
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit123] using c1067
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit281, unit231] using c1289
  have unit228 : (z 228 = true) := by
    simpa [unit227, unit226] using c1133
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  simpa [unit177, unit227, unit228, unit229] using c1186

theorem derive51_3120 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c3117 : ¬ (z 305 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c3118 : ¬ (z 201 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c2283 : (z 250 = true) ∨ (z 249 = true) ∨ (z 251 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3113 : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2237 : (z 198 = true) ∨ (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 248 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2186 : (z 197 = true) ∨ (z 247 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 249 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2232 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 197 = true))
    (c2181 : (z 196 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 198 = true))
    (c3119 : ¬ (z 200 = true) ∨ ¬ (z 248 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c2468 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2517 : (z 153 = true) ∨ (z 152 = true) ∨ (z 103 = true))
    (c2274 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 147 = true))
    (c19 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 104 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c66 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 105 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c117 : (z 105 = true) ∨ (z 104 = true) ∨ (z 106 = true))
    (c173 : (z 105 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 107 = true))
    (c2124 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c218 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 108 = true))
    (c229 : (z 107 = true) ∨ (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true))
    (c267 : (z 108 = true) ∨ (z 107 = true) ∨ (z 109 = true))
    (c2068 : (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2017 : (z 143 = true) ∨ (z 142 = true) ∨ (z 144 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c279 : (z 108 = true) ∨ (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 158 = true))
    (c323 : (z 108 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 110 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c335 : (z 262 = true) ∨ (z 210 = true) ∨ (z 212 = true) ∨ ¬ (z 160 = true))
    (c332 : (z 161 = true) ∨ ¬ (z 160 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 159 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c382 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 160 = true))
    (c429 : (z 111 = true) ∨ (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 161 = true))
    (c473 : (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 113 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1942 : (z 294 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1918 : (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c434 : (z 213 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1867 : (z 140 = true) ∨ (z 139 = true) ∨ (z 141 = true))
    (c480 : (z 214 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1839 : (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 242 = true))
    (c1824 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 138 = true))
    (c536 : (z 164 = true) ∨ (z 214 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 216 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1789 : (z 239 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 241 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c635 : (z 268 = true) ∨ (z 216 = true) ∨ (z 218 = true) ∨ ¬ (z 166 = true))
    (c623 : (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 116 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1674 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 135 = true))
    (c627 : (z 217 = true) ∨ (z 165 = true) ∨ (z 167 = true) ∨ ¬ (z 115 = true))
    (c642 : (z 268 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c679 : (z 116 = true) ∨ (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 166 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1618 : (z 135 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c685 : (z 269 = true) ∨ (z 217 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    (c740 : (z 220 = true) ∨ ¬ (z 219 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 218 = true))
    (c743 : (z 309 = true) ∨ (z 269 = true) ∨ (z 271 = true) ∨ ¬ (z 219 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1524 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 132 = true))
    (c1527 : (z 235 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 133 = true))
    (c790 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 219 = true))
    (c796 : (z 307 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1478 : (z 132 = true) ∨ (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 184 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1431 : (z 181 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 183 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1388 : (z 283 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c2989 : ¬ (z 226 = true) ∨ ¬ (z 171 = true) ∨ (z 223 = true) ∨ (z 276 = true) ∨ ¬ (z 224 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1041 : (z 276 = true) ∨ (z 275 = true) ∨ (z 277 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    : ¬ (z 248 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit301 : (z 301 = true) := by
    simpa [neg1, unit308] using c3116
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg2, neg1, unit301] using c2294
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg1, neg2, neg3] using c3117
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg3, unit303, unit305] using c2443
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg3] using c3110
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit257 : (z 257 = true) := by
    simpa [neg3, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg2, unit253, unit302, unit255, unit205, unit306] using c2567
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg1, neg2, neg3] using c3118
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit249 : (z 249 = true) := by
    simpa [neg2, unit251] using c2283
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit204 : (z 204 = true) := by
    simpa [unit254, unit255, unit205] using c2536
  have unit203 : (z 203 = true) := by
    simpa [unit252, unit204, neg2, unit253, unit303] using c2691
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit255, unit203] using c2532
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit205, unit204] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit259, unit157, unit207] using c188
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg3, unit211, unit261] using c346
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg1, unit301] using c2242
  have unit298 : (z 298 = true) := by
    simpa [unit299, neg1] using c2191
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, neg1, neg2, neg3] using c3113
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit198 : (z 198 = true) := by
    simpa [neg2, unit249, neg0] using c2237
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, neg0] using c2134
  have unit197 : (z 197 = true) := by
    simpa [unit247, neg0, unit249] using c2186
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit199 : (z 199 = true) := by
    simpa [unit198, unit249, unit197] using c2232
  have unit196 : (z 196 = true) := by
    simpa [unit197, neg0, unit198] using c2181
  have unit200 : ¬ (z 200 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3119
  have unit202 : (z 202 = true) := by
    simpa [unit201, unit200] using c2375
  have unit148 : (z 148 = true) := by
    simpa [unit200, unit199, unit198] using c2279
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit254, unit202, unit204] using c2480
  have unit151 : (z 151 = true) := by
    simpa [unit201, unit202, unit203] using c2428
  have unit153 : ¬ (z 153 = true) := by
    simpa [unit152, unit151] using c2468
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit149 : ¬ (z 149 = true) := by
    simpa [unit150, unit151] using c2368
  have unit103 : (z 103 = true) := by
    simpa [unit153, unit152] using c2517
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit149, unit148, unit199] using c2274
  have unit104 : ¬ (z 104 = true) := by
    simpa [unit153, unit103, unit154] using c19
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit105 : ¬ (z 105 = true) := by
    simpa [unit104, unit103] using c66
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit104] using c117
  have unit107 : ¬ (z 107 = true) := by
    simpa [unit105, unit106, unit157] using c173
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit146, unit145, unit196] using c2124
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit247, unit145, unit197] using c2130
  have unit108 : ¬ (z 108 = true) := by
    simpa [unit107, unit106] using c218
  have unit159 : (z 159 = true) := by
    simpa [unit107, unit158, unit157] using c229
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit107] using c267
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit144, unit145] using c2068
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit144] using c2017
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit160 : (z 160 = true) := by
    simpa [unit108, unit159, unit158] using c279
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit108, unit109, unit160] using c323
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit212 : (z 212 = true) := by
    simpa [unit262, unit210, unit160] using c335
  have unit161 : (z 161 = true) := by
    simpa [unit160, unit211, unit159] using c332
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, unit296, unit295] using c1995
  have unit192 : (z 192 = true) := by
    simpa [unit244, unit194, unit142] using c1977
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit143, unit142, unit193] using c1974
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit263, unit161, unit211] using c388
  have unit162 : (z 162 = true) := by
    simpa [unit161, unit212, unit160] using c382
  have unit163 : (z 163 = true) := by
    simpa [unit111, unit162, unit161] using c429
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit111, unit112, unit163] using c473
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit294, unit295] using c1942
  have unit191 : (z 191 = true) := by
    simpa [unit141, unit192, unit193] using c1928
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit141, unit142] using c1918
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit213, unit212] using c434
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, unit263, unit264] using c444
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit113, unit112] using c518
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit113] using c567
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit141] using c1867
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit214, unit112, unit162] using c480
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit291 : (z 291 = true) := by
    simpa [neg3, unit293, unit241] using c1843
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit292, unit242] using c1839
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit140, unit139, unit190] using c1824
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit164, unit214, unit215] using c536
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit239 : (z 239 = true) := by
    simpa [unit240, unit291, unit241] using c1789
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1768
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit218 : (z 218 = true) := by
    simpa [unit268, unit216, unit166] using c635
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit114, unit115, unit166] using c623
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit290, unit188, unit240] using c1738
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit238, unit136, unit188] using c1680
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit137, unit136, unit187] using c1674
  have unit167 : (z 167 = true) := by
    simpa [unit217, unit165, unit115] using c627
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit268, unit267] using c642
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit168 : (z 168 = true) := by
    simpa [unit116, unit167, unit166] using c679
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit135, unit136] using c1618
  have unit219 : (z 219 = true) := by
    simpa [unit269, unit217, unit167] using c685
  have unit169 : (z 169 = true) := by
    simpa [unit117, unit168, unit167] using c729
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit135] using c1567
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit270, unit218] using c740
  have unit271 : (z 271 = true) := by
    simpa [unit309, unit269, unit219] using c743
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit134, unit133, unit184] using c1524
  have unit183 : (z 183 = true) := by
    simpa [unit235, unit185, unit133] using c1527
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit271, unit219] using c790
  have unit272 : ¬ (z 272 = true) := by
    simpa [neg3, unit220, unit270] using c796
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit182 : (z 182 = true) := by
    simpa [unit132, unit183, unit184] using c1478
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit181 : (z 181 = true) := by
    simpa [unit182, unit233, unit183] using c1431
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit282 : (z 282 = true) := by
    simpa [unit283, unit284] using c1391
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit283, unit181, unit233] using c1388
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit171, unit223, unit276, unit224] using c2989
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit277 : (z 277 = true) := by
    simpa [unit276, unit275] using c1041
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  simpa [unit280, unit279, unit281] using c1241

theorem derive51_3121 (z : ℕ → Bool)
    (c726 : (z 168 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c730 : (z 219 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 169 = true))
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c674 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 115 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c567 : (z 114 = true) ∨ (z 113 = true) ∨ (z 115 = true))
    : ¬ (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true) ∨ (z 166 = true) ∨ (z 113 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit168 : (z 168 = true) := by
    simpa [neg2, neg0] using c726
  have unit117 : ¬ (z 117 = true) := by
    simpa [neg1, neg2, neg0] using c730
  have unit116 : (z 116 = true) := by
    simpa [neg3, neg2, unit168] using c678
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit117, unit116, neg2] using c674
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit115, unit116] using c618
  simpa [unit114, neg4, unit115] using c567

theorem derive51_3122 (z : ℕ → Bool)
    (c2643 : ¬ (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 191 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 238 = true) ∨ (z 189 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    : ¬ (z 186 = true) ∨ ¬ (z 191 = true) ∨ (z 238 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 189 = true) ∨ (z 242 = true) ∨ (z 192 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg8, neg7, neg2, neg6] using c2643
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit187, neg0] using c1676
  simpa [unit188, unit187, neg6] using c1725

theorem derive51_3124 (z : ℕ → Bool)
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1138 : (z 278 = true) ∨ ¬ (z 176 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c1082 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true))
    : ¬ (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true) ∨ (z 225 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit227 : (z 227 = true) := by
    simpa [neg2, neg0] using c1134
  have unit176 : ¬ (z 176 = true) := by
    simpa [neg1, neg2, neg0] using c1138
  have unit175 : (z 175 = true) := by
    simpa [neg4, neg2, unit227] using c1086
  simpa [unit176, unit175, neg2, neg3] using c1082

theorem derive51_3125 (z : ℕ → Bool)
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c926 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c3124 : ¬ (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true) ∨ (z 225 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 276 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true) ∨ (z 222 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit224 : ¬ (z 224 = true) := by
    simpa [neg0, neg5, neg4] using c936
  have unit173 : ¬ (z 173 = true) := by
    simpa [neg0, neg1] using c926
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, neg4] using c984
  have unit174 : (z 174 = true) := by
    simpa [unit173, neg0] using c975
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, neg3, neg2] using c1044
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg11, unit226, neg2] using c1096
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit278, unit226, unit174, unit225] using c3124
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit231 : (z 231 = true) := by
    simpa [unit281, unit282, neg6] using c1344
  have unit232 : (z 232 = true) := by
    simpa [neg7, neg6, unit282] using c1395
  have unit233 : (z 233 = true) := by
    simpa [unit232, neg6, unit231] using c1390
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit232, neg7, neg8, neg9] using c2616
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg7, unit232, neg8] using c1438
  have unit183 : (z 183 = true) := by
    simpa [neg9, neg8, unit233] using c1487
  have unit184 : (z 184 = true) := by
    simpa [unit185, neg10] using c1575
  simpa [unit182, unit183, neg8, unit184] using c1481

theorem derive51_3126 (z : ℕ → Bool)
    (c678 : (z 116 = true) ∨ (z 166 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 168 = true))
    (c729 : (z 117 = true) ∨ (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 167 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c673 : (z 115 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 117 = true))
    (c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c3125 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 276 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true) ∨ (z 222 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ (z 307 = true))
    (c878 : (z 120 = true) ∨ (z 170 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 172 = true))
    (c818 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c822 : (z 170 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 120 = true))
    (c772 : (z 169 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c716 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 65 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c620 : (z 64 = true) ∨ (z 114 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 116 = true))
    (c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c518 : (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c566 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 62 = true))
    (c419 : (z 162 = true) ∨ (z 110 = true) ∨ (z 112 = true) ∨ ¬ (z 60 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    : ¬ (z 168 = true) ∨ ¬ (z 276 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true) ∨ (z 222 = true) ∨ (z 169 = true) ∨ ¬ (z 167 = true) ∨ (z 166 = true) ∨ (z 113 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16⟩
  have unit116 : (z 116 = true) := by
    simpa [neg7, neg6, neg0] using c678
  have unit117 : (z 117 = true) := by
    simpa [neg5, neg0, neg6] using c729
  have unit170 : ¬ (z 170 = true) := by
    simpa [neg5, neg0] using c776
  have unit115 : (z 115 = true) := by
    simpa [unit116, neg6, unit117] using c673
  have unit118 : (z 118 = true) := by
    simpa [unit117, neg0, unit116] using c724
  have unit171 : (z 171 = true) := by
    simpa [unit170, neg5] using c825
  have unit172 : (z 172 = true) := by
    simpa [unit171, neg1, neg2, neg3, neg4, neg9, neg10, neg11, neg12, neg13, neg16] using c3125
  have unit120 : (z 120 = true) := by
    simpa [unit170, unit171, unit172] using c878
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit120] using c818
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit170, unit118, unit120] using c822
  have unit67 : ¬ (z 67 = true) := by
    simpa [neg5, unit117, unit119] using c772
  have unit66 : (z 66 = true) := by
    simpa [unit67, unit68] using c759
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit67, unit66, unit117] using c716
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit65, unit66] using c660
  have unit114 : (z 114 = true) := by
    simpa [unit64, unit115, unit116] using c620
  have unit63 : (z 63 = true) := by
    simpa [unit64, unit65] using c609
  have unit112 : ¬ (z 112 = true) := by
    simpa [neg8, unit114] using c518
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit64, unit63, unit114] using c566
  have unit60 : ¬ (z 60 = true) := by
    simpa [neg14, neg15, unit112] using c419
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit62, unit63] using c510
  simpa [unit61, unit60, unit62] using c459

theorem derive51_3127 (z : ℕ → Bool)
    (c876 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c828 : (z 119 = true) ∨ (z 169 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 171 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c768 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 119 = true))
    : ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ (z 116 = true) ∨ (z 222 = true) ∨ (z 169 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit171 : (z 171 = true) := by
    simpa [neg1, neg0] using c876
  have unit120 : ¬ (z 120 = true) := by
    simpa [neg3, neg1, neg0] using c880
  have unit119 : (z 119 = true) := by
    simpa [neg4, neg1, unit171] using c828
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit120, unit119, neg1] using c824
  have unit117 : (z 117 = true) := by
    simpa [neg2, unit118] using c717
  simpa [unit118, unit117, unit119] using c768

theorem derive51_3128 (z : ℕ → Bool)
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1390 : (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 231 = true))
    (c2616 : ¬ (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ ¬ (z 185 = true))
    (c1438 : (z 284 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 234 = true))
    (c1487 : (z 183 = true) ∨ (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 233 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1481 : (z 182 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 184 = true))
    : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg1] using c1242
  have unit282 : (z 282 = true) := by
    simpa [unit281, neg0] using c1291
  have unit232 : (z 232 = true) := by
    simpa [neg3, neg2, unit282] using c1395
  have unit231 : (z 231 = true) := by
    simpa [unit281, unit282, neg2] using c1344
  have unit233 : (z 233 = true) := by
    simpa [unit232, neg2, unit231] using c1390
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit232, neg3, neg4, neg5] using c2616
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg3, unit232, neg4] using c1438
  have unit183 : (z 183 = true) := by
    simpa [neg5, neg4, unit233] using c1487
  have unit184 : (z 184 = true) := by
    simpa [unit185, neg6] using c1575
  simpa [unit182, unit183, neg4, unit184] using c1481

theorem derive51_3129 (z : ℕ → Bool)
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c527 : (z 215 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 113 = true))
    (c576 : (z 165 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c625 : (z 166 = true) ∨ (z 165 = true) ∨ (z 167 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c688 : (z 269 = true) ∨ ¬ (z 167 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c3121 : ¬ (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 167 = true) ∨ (z 166 = true) ∨ (z 113 = true))
    (c786 : (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c3126 : ¬ (z 168 = true) ∨ ¬ (z 276 = true) ∨ (z 275 = true) ∨ ¬ (z 223 = true) ∨ (z 222 = true) ∨ (z 169 = true) ∨ ¬ (z 167 = true) ∨ (z 166 = true) ∨ (z 113 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c775 : (z 169 = true) ∨ (z 168 = true) ∨ (z 170 = true))
    (c3127 : ¬ (z 172 = true) ∨ ¬ (z 170 = true) ∨ (z 116 = true) ∨ (z 222 = true) ∨ (z 169 = true))
    (c936 : (z 172 = true) ∨ (z 222 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 224 = true))
    (c984 : (z 224 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c1033 : (z 225 = true) ∨ (z 224 = true) ∨ (z 226 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1096 : (z 307 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c3128 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c3124 : ¬ (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 174 = true) ∨ (z 225 = true))
    (c1086 : (z 175 = true) ∨ (z 225 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 227 = true))
    (c2947 : (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 223 = true) ∨ (z 221 = true) ∨ (z 274 = true) ∨ (z 224 = true))
    : (z 165 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit217 : (z 217 = true) := by
    simpa [neg8, neg9] using c583
  have unit164 : (z 164 = true) := by
    simpa [neg10, neg11] using c475
  have unit113 : ¬ (z 113 = true) := by
    simpa [neg9, neg10, neg0] using c527
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg0, unit164] using c576
  have unit167 : (z 167 = true) := by
    simpa [unit166, neg0] using c625
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit166, neg8, unit217] using c636
  have unit219 : ¬ (z 219 = true) := by
    simpa [neg7, unit167, unit217] using c688
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, neg6] using c792
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit219, unit167, unit166, unit113] using c3121
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit169, unit219, unit220] using c786
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg13, unit223, unit273] using c946
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit276, unit275, unit223, unit222, unit169, unit167, unit166, unit113, neg1, neg2, neg3, neg4, neg5, neg11, neg12, neg13] using c3126
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit218, unit166, unit168] using c677
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit168] using c775
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit170, unit116, unit222, unit169] using c3127
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit172, unit222, unit223] using c936
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit224, unit223] using c984
  have unit226 : (z 226 = true) := by
    simpa [unit225, unit224] using c1033
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit278 : ¬ (z 278 = true) := by
    simpa [neg13, unit226, unit276] using c1096
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit280 : (z 280 = true) := by
    simpa [unit279, neg1, neg2, neg3, neg4, neg5] using c3128
  have unit228 : (z 228 = true) := by
    simpa [unit278, unit279, unit280] using c1194
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c1134
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit228, unit278, unit226, unit225] using c3124
  have unit175 : (z 175 = true) := by
    simpa [unit225, unit226, unit227] using c1086
  simpa [unit174, unit175, unit223, unit221, unit274, unit224] using c2947

theorem derive51_3130 (z : ℕ → Bool)
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2269 : (z 199 = true) ∨ (z 147 = true) ∨ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2267 : (z 148 = true) ∨ (z 147 = true) ∨ (z 149 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2179 : (z 146 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c3021 : (z 101 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2684 : ¬ (z 143 = true) ∨ ¬ (z 145 = true) ∨ (z 97 = true) ∨ (z 195 = true) ∨ (z 146 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c2683 : (z 193 = true) ∨ ¬ (z 189 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 241 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c1646 : (z 309 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c3122 : ¬ (z 186 = true) ∨ ¬ (z 191 = true) ∨ (z 238 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 189 = true) ∨ (z 242 = true) ∨ (z 192 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c3129 : (z 165 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true))
    (c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c420 : (z 60 = true) ∨ (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 112 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c416 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 59 = true))
    : (z 147 = true) ∨ ¬ (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg20, neg18] using c2226
  have unit308 : (z 308 = true) := by
    simpa [neg24] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg24, unit308] using c46
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit199, neg0, neg17] using c2269
  have unit148 : (z 148 = true) := by
    simpa [neg0, neg17] using c2267
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg17, unit148] using c2318
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg0, unit148] using c2218
  have unit100 : (z 100 = true) := by
    simpa [unit150, neg15, neg16] using c2420
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit146, neg20, neg18] using c2179
  have unit145 : (z 145 = true) := by
    simpa [unit146, neg0] using c2167
  have unit101 : (z 101 = true) := by
    simpa [unit146, unit148, unit150, unit199, neg16, neg14] using c3021
  have unit102 : (z 102 = true) := by
    simpa [unit101, neg16, unit100] using c2466
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit196, neg18] using c2126
  have unit52 : (z 52 = true) := by
    simpa [unit102, neg14, unit101] using c2516
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg23, neg19] using c2087
  have unit194 : (z 194 = true) := by
    simpa [unit195, unit196] using c2075
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit145, unit97, unit195, unit146] using c2684
  have unit53 : (z 53 = true) := by
    simpa [unit52, neg13, unit102] using c12
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, neg19] using c2034
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit143, unit195, unit194] using c2029
  have unit54 : (z 54 = true) := by
    simpa [unit53, neg12, unit52] using c64
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, neg22, neg21] using c1995
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit193, unit194] using c1976
  have unit55 : (z 55 = true) := by
    simpa [unit54, neg11, unit53] using c116
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, neg21] using c1946
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, unit244, unit243] using c1937
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit193] using c1925
  have unit56 : (z 56 = true) := by
    simpa [unit55, neg10, unit54] using c166
  have unit57 : (z 57 = true) := by
    simpa [unit56, neg9, unit55] using c216
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg7, unit57, neg9] using c272
  have unit58 : (z 58 = true) := by
    simpa [unit57, neg8, unit56] using c266
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit193, unit192, unit245, unit195, unit241] using c2683
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, neg8] using c318
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, unit241, unit240] using c1787
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit110, neg6, neg5] using c378
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit239, unit240] using c1734
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg4, unit111, neg5] using c430
  have unit237 : (z 237 = true) := by
    simpa [unit238, unit239] using c1683
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, neg4, neg3] using c486
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit309, unit237, unit289] using c1646
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, neg3] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, neg2, neg1] using c594
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg24, unit217, neg1] using c646
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit191, unit238, unit143, unit146, unit196, unit189, unit242, unit192] using c3122
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit186, unit238, unit237] using c1637
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c1584
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, unit286] using c1496
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit165 : (z 165 = true) := by
    simpa [unit283, unit284, unit234, unit235, unit186, unit270, unit269, unit216, unit215, unit163, unit162, unit110, neg24] using c3129
  have unit113 : (z 113 = true) := by
    simpa [unit163, unit164, unit165] using c528
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit113] using c468
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit163, unit111, unit113] using c472
  have unit60 : (z 60 = true) := by
    simpa [unit110, unit111, unit112] using c420
  have unit59 : (z 59 = true) := by
    simpa [unit58, unit60] using c360
  simpa [unit61, unit60, unit111, unit59] using c416

theorem derive51_3131 (z : ℕ → Bool)
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c420 : (z 60 = true) ∨ (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 112 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c416 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 59 = true))
    : ¬ (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true) ∨ (z 110 = true) ∨ ¬ (z 58 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit112 : (z 112 = true) := by
    simpa [neg2, neg0] using c468
  have unit61 : ¬ (z 61 = true) := by
    simpa [neg1, neg2, neg0] using c472
  have unit60 : (z 60 = true) := by
    simpa [neg3, neg2, unit112] using c420
  have unit59 : (z 59 = true) := by
    simpa [neg4, unit60] using c360
  simpa [unit61, unit60, neg2, unit59] using c416

theorem derive51_3132 (z : ℕ → Bool)
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2683 : (z 193 = true) ∨ ¬ (z 189 = true) ∨ (z 192 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 241 = true))
    (c3122 : ¬ (z 186 = true) ∨ ¬ (z 191 = true) ∨ (z 238 = true) ∨ (z 143 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 189 = true) ∨ (z 242 = true) ∨ (z 192 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c3129 : (z 165 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true))
    : ¬ (z 191 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit240 : (z 240 = true) := by
    simpa [neg4, neg6] using c1833
  have unit308 : (z 308 = true) := by
    simpa [neg19] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg19, unit308] using c46
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg5, neg0] using c1926
  have unit143 : ¬ (z 143 = true) := by
    simpa [neg15, unit193, neg16] using c2027
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit193, neg5, neg15, neg16, neg4] using c2683
  have unit186 : ¬ (z 186 = true) := by
    simpa [neg0, neg3, unit143, neg17, neg18, unit189, neg6, neg5] using c3122
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, neg4, unit240] using c1787
  have unit237 : (z 237 = true) := by
    simpa [neg3, unit239] using c1683
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit186, neg3, unit237] using c1637
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, unit237] using c1584
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, neg2, neg1] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, neg1] using c1496
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  simpa [neg7, unit283, unit284, unit234, unit235, unit186, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg19] using c3129

theorem derive51_3133 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1637 : (z 186 = true) ∨ (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 236 = true))
    (c1584 : (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 237 = true))
    (c1533 : (z 235 = true) ∨ (z 234 = true) ∨ (z 236 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1496 : (z 309 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c3129 : (z 165 = true) ∨ ¬ (z 283 = true) ∨ (z 284 = true) ∨ ¬ (z 234 = true) ∨ (z 235 = true) ∨ (z 186 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true))
    : (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 238 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit308 : (z 308 = true) := by
    simpa [neg13] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg13, unit308] using c46
  have unit236 : ¬ (z 236 = true) := by
    simpa [neg0, neg4, neg1] using c1637
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit236, neg1] using c1584
  have unit234 : (z 234 = true) := by
    simpa [unit235, unit236] using c1533
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, neg3, neg2] using c1545
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit309, unit234, neg2] using c1496
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  simpa [neg5, unit283, unit284, unit234, unit235, neg0, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13] using c3129

theorem derive51_3134 (z : ℕ → Bool)
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c3132 : ¬ (z 191 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 238 = true) ∨ (z 241 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 245 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1925 : (z 192 = true) ∨ (z 191 = true) ∨ (z 193 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    (c1978 : (z 142 = true) ∨ (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 194 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c2071 : (z 93 = true) ∨ (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 143 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1965 : (z 90 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 92 = true))
    (c1922 : (z 192 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 142 = true))
    (c1915 : (z 89 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1817 : (z 139 = true) ∨ (z 138 = true) ∨ (z 140 = true))
    (c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1683 : (z 238 = true) ∨ (z 237 = true) ∨ (z 239 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c3133 : (z 186 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 286 = true) ∨ (z 287 = true) ∨ (z 238 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 307 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1771 : (z 87 = true) ∨ (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 137 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c1765 : (z 86 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 88 = true))
    : (z 238 = true) ∨ ¬ (z 289 = true) ∨ (z 290 = true) ∨ (z 241 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ ¬ (z 95 = true) ∨ (z 245 = true) ∨ (z 145 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit240 : (z 240 = true) := by
    simpa [neg3, neg5] using c1833
  have unit194 : (z 194 = true) := by
    simpa [neg17, neg19] using c2075
  have unit144 : (z 144 = true) := by
    simpa [neg16, neg18] using c2117
  have unit288 : ¬ (z 288 = true) := by
    simpa [neg0, neg2, neg1] using c1695
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, neg1] using c1642
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit286, unit287, neg0, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg15, neg17, neg18, neg19, neg20] using c3132
  have unit190 : (z 190 = true) := by
    simpa [unit191, neg4] using c1875
  have unit193 : (z 193 = true) := by
    simpa [neg4, unit191] using c1925
  have unit143 : (z 143 = true) := by
    simpa [neg17, unit194, unit193] using c2029
  have unit142 : (z 142 = true) := by
    simpa [neg4, unit193, unit194] using c1978
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit93 : (z 93 = true) := by
    simpa [neg16, unit144, unit143] using c2071
  have unit94 : (z 94 = true) := by
    simpa [unit93, neg14] using c2110
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit142, unit92] using c1965
  have unit140 : ¬ (z 140 = true) := by
    simpa [neg4, unit90, unit142] using c1922
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit141, unit91] using c1915
  have unit139 : ¬ (z 139 = true) := by
    simpa [unit140, unit141] using c1868
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit140] using c1817
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit139, unit191, unit190] using c1829
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit189, neg3, unit240] using c1787
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit237 : (z 237 = true) := by
    simpa [neg0, unit239] using c1683
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit186 : (z 186 = true) := by
    simpa [unit237, unit286, unit287, neg0, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg20] using c3133
  have unit136 : (z 136 = true) := by
    simpa [unit188, unit187, unit186] using c1679
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit188, unit136, unit138] using c1722
  have unit137 : (z 137 = true) := by
    simpa [unit136, unit138] using c1718
  have unit87 : (z 87 = true) := by
    simpa [unit139, unit138, unit137] using c1771
  have unit88 : (z 88 = true) := by
    simpa [unit87, unit89] using c1810
  simpa [unit86, unit87, unit138, unit88] using c1765

theorem derive51_3135 (z : ℕ → Bool)
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c3134 : (z 238 = true) ∨ ¬ (z 289 = true) ∨ (z 290 = true) ∨ (z 241 = true) ∨ (z 192 = true) ∨ (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ ¬ (z 95 = true) ∨ (z 245 = true) ∨ (z 145 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1787 : (z 189 = true) ∨ (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 239 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    : (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 244 = true) ∨ ¬ (z 95 = true) ∨ (z 245 = true) ∨ (z 145 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18⟩
  have unit292 : (z 292 = true) := by
    simpa [neg9, neg10] using c1891
  have unit243 : (z 243 = true) := by
    simpa [neg11, neg13] using c1983
  have unit308 : (z 308 = true) := by
    simpa [neg18] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg18, unit308] using c46
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg10, neg0, neg11] using c1935
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg0, unit243] using c1884
  have unit240 : (z 240 = true) := by
    simpa [unit241, neg0] using c1833
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, neg9, unit292] using c1845
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit238 : (z 238 = true) := by
    simpa [unit289, unit290, unit241, unit192, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg12, neg13, neg14, neg15, neg16, neg17, neg18] using c3134
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit290, unit238, unit240] using c1738
  have unit239 : (z 239 = true) := by
    simpa [unit238, unit240] using c1734
  have unit189 : (z 189 = true) := by
    simpa [unit241, unit240, unit239] using c1787
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit188, unit189, unit240] using c1781
  have unit191 : (z 191 = true) := by
    simpa [unit190, unit192] using c1875
  simpa [unit190, unit189, unit191] using c1826

theorem derive51_3136 (z : ℕ → Bool)
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3130 : (z 147 = true) ∨ ¬ (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2177 : (z 248 = true) ∨ (z 196 = true) ∨ (z 198 = true) ∨ ¬ (z 146 = true))
    (c2126 : (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2589 : (z 148 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 146 = true) ∨ (z 198 = true))
    (c2168 : (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2117 : (z 145 = true) ∨ (z 144 = true) ∨ (z 146 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2075 : (z 195 = true) ∨ (z 194 = true) ∨ (z 196 = true))
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2271 : (z 97 = true) ∨ (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 147 = true))
    (c2215 : (z 95 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 97 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c3021 : (z 101 = true) ∨ (z 146 = true) ∨ ¬ (z 148 = true) ∨ (z 150 = true) ∨ (z 199 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c2516 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 101 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c116 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 53 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c266 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 56 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c3131 : ¬ (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true) ∨ (z 110 = true) ∨ ¬ (z 58 = true))
    (c528 : (z 113 = true) ∨ (z 163 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 165 = true))
    (c3135 : (z 242 = true) ∨ (z 165 = true) ∨ ¬ (z 270 = true) ∨ (z 269 = true) ∨ (z 216 = true) ∨ (z 215 = true) ∨ (z 163 = true) ∨ (z 162 = true) ∨ (z 110 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ (z 244 = true) ∨ ¬ (z 95 = true) ∨ (z 245 = true) ∨ (z 145 = true) ∨ (z 195 = true) ∨ (z 146 = true) ∨ (z 196 = true) ∨ (z 307 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1980 : (z 244 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2029 : (z 143 = true) ∨ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true))
    : (z 196 = true) ∨ ¬ (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25⟩
  have unit246 : (z 246 = true) := by
    simpa [neg24, neg21] using c2133
  have unit147 : (z 147 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg18, neg19, unit246, neg20, neg22, neg23, neg24, neg25] using c3130
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg20, neg19] using c2226
  have unit308 : (z 308 = true) := by
    simpa [neg25] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg25, unit308] using c46
  have unit146 : ¬ (z 146 = true) := by
    simpa [neg21, neg0, neg20] using c2177
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg0, neg19] using c2126
  have unit148 : (z 148 = true) := by
    simpa [neg16, neg17, neg18, unit146, neg20] using c2589
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit146, unit147] using c2168
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit146] using c2117
  have unit96 : (z 96 = true) := by
    simpa [unit146, unit147, unit148] using c2220
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg24, unit246] using c2087
  have unit194 : (z 194 = true) := by
    simpa [unit195, neg0] using c2075
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg18, unit148] using c2318
  have unit97 : (z 97 = true) := by
    simpa [neg18, unit148, unit147] using c2271
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit147, unit97] using c2215
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit100 : (z 100 = true) := by
    simpa [unit150, neg15, neg16] using c2420
  have unit101 : (z 101 = true) := by
    simpa [unit146, unit148, unit150, unit199, neg16, neg14] using c3021
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, neg23, neg22] using c1995
  have unit102 : (z 102 = true) := by
    simpa [unit101, neg16, unit100] using c2466
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, neg22] using c1946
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
  have unit109 : ¬ (z 109 = true) := by
    simpa [neg7, unit57, neg9] using c272
  have unit58 : (z 58 = true) := by
    simpa [unit57, neg8, unit56] using c266
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit109, neg8] using c318
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit110, neg6, neg5] using c378
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg4, unit111, neg5] using c430
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, neg4, neg3] using c486
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, neg3] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, neg2, neg1] using c594
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg25, unit217, neg1] using c646
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit113 : ¬ (z 113 = true) := by
    simpa [unit163, unit111, unit110, unit58] using c3131
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit113, unit163, unit164] using c528
  have unit242 : (z 242 = true) := by
    simpa [unit165, unit270, unit269, unit216, unit215, unit163, unit162, unit110, unit293, unit294, unit244, unit95, unit245, unit145, unit195, unit146, neg0, neg25] using c3135
  have unit192 : (z 192 = true) := by
    simpa [unit244, unit243, unit242] using c1937
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit244, unit192, unit194] using c1980
  have unit193 : (z 193 = true) := by
    simpa [unit192, unit194] using c1976
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit142, unit194, unit144] using c2023
  simpa [unit143, unit195, unit194, unit193] using c2029

theorem derive51_3137 (z : ℕ → Bool)
    (c2318 : (z 149 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2677 : ¬ (z 146 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 148 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2415 : (z 99 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 101 = true))
    (c2460 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 102 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    : ¬ (z 148 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg7, neg0] using c2318
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg2, neg0, neg7, neg8] using c2677
  have unit100 : (z 100 = true) := by
    simpa [unit150, neg5, neg6] using c2420
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit99, unit100, neg5] using c2415
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit101, unit100] using c2460
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, neg4, neg3] using c2676
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit56, neg1] using c210
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, neg4] using c11
  have unit54 : (z 54 = true) := by
    simpa [unit55, unit56] using c159
  simpa [unit53, unit52, unit54] using c58

theorem derive51_3138 (z : ℕ → Bool)
    (c271 : (z 57 = true) ∨ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c3137 : ¬ (z 148 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c265 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 58 = true))
    (c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true))
    (c419 : (z 162 = true) ∨ (z 110 = true) ∨ (z 112 = true) ∨ ¬ (z 60 = true))
    (c471 : (z 61 = true) ∨ (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 111 = true))
    : (z 109 = true) ∨ (z 110 = true) ∨ (z 162 = true) ∨ (z 113 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15⟩
  have unit57 : (z 57 = true) := by
    simpa [neg0, neg5, neg6] using c271
  have unit111 : (z 111 = true) := by
    simpa [neg1, neg0] using c367
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit57, neg4, neg7, neg9, neg11, neg12, neg14, neg15] using c3137
  have unit150 : (z 150 = true) := by
    simpa [neg14, unit148] using c2317
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg13, unit150, neg12] using c2422
  have unit99 : (z 99 = true) := by
    simpa [neg14, unit150, neg11] using c2370
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit100, unit99] using c2410
  have unit102 : (z 102 = true) := by
    simpa [unit101, unit100] using c2459
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit101, unit102, neg10] using c2515
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit52, unit102] using c6
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit52, unit102, neg8, neg5] using c2791
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit52] using c57
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, neg8] using c115
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit55, unit54] using c160
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit56, unit57, neg5] using c265
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c359
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, unit111] using c415
  have unit112 : (z 112 = true) := by
    simpa [neg2, neg1, unit60] using c419
  simpa [unit61, neg3, unit112, unit111] using c471

theorem derive51_3139 (z : ℕ → Bool)
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c377 : (z 212 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 110 = true))
    (c3138 : (z 109 = true) ∨ (z 110 = true) ∨ (z 162 = true) ∨ (z 113 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c469 : (z 163 = true) ∨ (z 111 = true) ∨ (z 113 = true) ∨ ¬ (z 61 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    : (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 113 = true) ∨ ¬ (z 146 = true) ∨ (z 212 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit162 : ¬ (z 162 = true) := by
    simpa [neg0, neg1] using c476
  have unit110 : ¬ (z 110 = true) := by
    simpa [neg4, neg5, unit162] using c377
  have unit109 : (z 109 = true) := by
    simpa [unit110, unit162, neg2, neg3, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c3138
  have unit57 : ¬ (z 57 = true) := by
    simpa [neg6, neg8, unit109] using c272
  have unit58 : (z 58 = true) := by
    simpa [unit110, unit109, neg7] using c321
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit110, unit109] using c368
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, unit58, unit109] using c315
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit61 : ¬ (z 61 = true) := by
    simpa [neg0, unit111, neg2] using c469
  simpa [unit60, unit59, unit61] using c409

theorem derive51_3140 (z : ℕ → Bool)
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    : ¬ (z 163 = true) ∨ (z 113 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg2, neg3, neg0] using c430
  have unit162 : (z 162 = true) := by
    simpa [neg3, neg0] using c426
  have unit112 : (z 112 = true) := by
    simpa [unit111, neg1] using c467
  have unit110 : (z 110 = true) := by
    simpa [neg4, neg3, unit162] using c378
  simpa [unit111, unit110, unit112] using c418

theorem derive51_3141 (z : ℕ → Bool)
    (c3140 : ¬ (z 163 = true) ∨ (z 113 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true))
    (c3139 : (z 163 = true) ∨ ¬ (z 164 = true) ∨ (z 113 = true) ∨ ¬ (z 146 = true) ∨ (z 212 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c429 : (z 111 = true) ∨ (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 161 = true))
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c471 : (z 61 = true) ∨ (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 111 = true))
    (c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    : (z 113 = true) ∨ ¬ (z 146 = true) ∨ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17⟩
  have unit163 : ¬ (z 163 = true) := by
    simpa [neg0, neg2, neg4, neg5] using c3140
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, neg0, neg1, neg3, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17] using c3139
  have unit162 : (z 162 = true) := by
    simpa [unit163, unit164] using c475
  have unit110 : (z 110 = true) := by
    simpa [neg5, neg4, unit162] using c378
  have unit111 : (z 111 = true) := by
    simpa [unit163, unit162, neg4] using c429
  have unit109 : (z 109 = true) := by
    simpa [neg7, unit110] using c318
  have unit58 : ¬ (z 58 = true) := by
    simpa [neg5, neg7, unit110] using c322
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit162, unit110] using c424
  have unit57 : ¬ (z 57 = true) := by
    simpa [neg6, neg8, unit109] using c272
  have unit59 : (z 59 = true) := by
    simpa [unit58, unit57] using c309
  have unit61 : (z 61 = true) := by
    simpa [neg0, unit112, unit111] using c471
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, unit59, unit110] using c365
  simpa [unit60, unit59, unit61] using c410

theorem derive51_3142 (z : ℕ → Bool)
    (c318 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c216 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 55 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c109 : (z 54 = true) ∨ (z 53 = true) ∨ (z 55 = true))
    (c64 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 52 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2420 : (z 100 = true) ∨ (z 150 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    : ¬ (z 110 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit109 : (z 109 = true) := by
    simpa [neg3, neg0] using c318
  have unit58 : ¬ (z 58 = true) := by
    simpa [neg1, neg3, neg0] using c322
  have unit57 : ¬ (z 57 = true) := by
    simpa [neg2, neg4, unit109] using c272
  have unit56 : (z 56 = true) := by
    simpa [unit57, unit58] using c259
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit57, unit56, neg4] using c216
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit55, unit56] using c160
  have unit53 : (z 53 = true) := by
    simpa [unit54, unit55] using c109
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit54, unit53, neg5] using c64
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit52, unit53] using c6
  have unit101 : (z 101 = true) := by
    simpa [unit102, unit52] using c2509
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, neg7] using c2466
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2410
  have unit150 : (z 150 = true) := by
    simpa [unit100, neg6, neg7] using c2420
  simpa [unit99, neg8, unit150, neg6] using c2370

theorem derive51_3143 (z : ℕ → Bool)
    (c272 : (z 159 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 109 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c368 : (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c315 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 59 = true))
    (c3000 : (z 57 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 103 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c470 : (z 61 = true) ∨ (z 111 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 113 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c524 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 112 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c166 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 54 = true))
    (c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c574 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 113 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c12 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 102 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c622 : (z 166 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c668 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c717 : (z 117 = true) ∨ (z 116 = true) ∨ (z 118 = true))
    (c728 : (z 117 = true) ∨ (z 167 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 169 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c786 : (z 169 = true) ∨ (z 219 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 221 = true))
    (c776 : (z 169 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 170 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c769 : (z 169 = true) ∨ (z 117 = true) ∨ (z 119 = true) ∨ ¬ (z 67 = true))
    (c2222 : (z 198 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c834 : (z 221 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c883 : (z 222 = true) ∨ (z 221 = true) ∨ (z 223 = true))
    (c825 : (z 170 = true) ∨ (z 169 = true) ∨ (z 171 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c821 : (z 68 = true) ∨ (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 118 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c946 : (z 307 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c877 : (z 222 = true) ∨ (z 170 = true) ∨ (z 172 = true) ∨ ¬ (z 120 = true))
    (c2159 : (z 95 = true) ∨ (z 94 = true) ∨ (z 96 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true))
    (c935 : (z 274 = true) ∨ (z 222 = true) ∨ (z 224 = true) ∨ ¬ (z 172 = true))
    (c932 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 171 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c974 : (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 121 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c988 : (z 275 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 223 = true) ∨ ¬ (z 225 = true))
    (c2070 : (z 93 = true) ∨ (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true))
    (c2020 : (z 92 = true) ∨ (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 144 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c1030 : (z 225 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 175 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1009 : (z 72 = true) ∨ (z 71 = true) ∨ (z 73 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c1076 : (z 175 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1065 : (z 72 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 74 = true))
    (c1072 : (z 175 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 125 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c1125 : (z 176 = true) ∨ (z 175 = true) ∨ (z 177 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1110 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c1118 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 126 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1159 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c1178 : (z 126 = true) ∨ (z 176 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 178 = true))
    (c1167 : (z 126 = true) ∨ (z 125 = true) ∨ (z 127 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c1233 : (z 229 = true) ∨ (z 228 = true) ∨ (z 230 = true))
    (c1215 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 127 = true) ∨ ¬ (z 77 = true))
    (c1219 : (z 178 = true) ∨ (z 126 = true) ∨ (z 128 = true) ∨ ¬ (z 76 = true))
    (c1226 : (z 178 = true) ∨ ¬ (z 177 = true) ∨ ¬ (z 179 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c1260 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c1271 : (z 77 = true) ∨ (z 129 = true) ∨ ¬ (z 128 = true) ∨ ¬ (z 127 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1275 : (z 179 = true) ∨ (z 178 = true) ∨ (z 180 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1720 : (z 86 = true) ∨ (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 138 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1321 : (z 78 = true) ∨ (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 128 = true))
    (c1327 : (z 231 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1677 : (z 238 = true) ∨ (z 186 = true) ∨ (z 188 = true) ∨ ¬ (z 136 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1380 : (z 232 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    : ¬ (z 109 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ (z 110 = true) ∨ ¬ (z 113 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true) ∨ (z 244 = true) ∨ (z 194 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20, neg21, neg22, neg23, neg24, neg25, neg26, neg27⟩
  have unit57 : ¬ (z 57 = true) := by
    simpa [neg17, neg19, neg0] using c272
  have unit58 : (z 58 = true) := by
    simpa [neg6, neg0, neg18] using c321
  have unit111 : ¬ (z 111 = true) := by
    simpa [neg6, neg0] using c368
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit57, unit58] using c260
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit57, unit58, neg0] using c315
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit57, neg20, unit58, neg21] using c3000
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit112 : (z 112 = true) := by
    simpa [unit111, neg6] using c417
  have unit61 : (z 61 = true) := by
    simpa [unit111, unit112, neg7] using c470
  have unit55 : (z 55 = true) := by
    simpa [unit56, unit57] using c209
  have unit114 : (z 114 = true) := by
    simpa [neg7, neg5, unit112] using c524
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit112] using c465
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit56, unit55, neg20] using c166
  have unit166 : ¬ (z 166 = true) := by
    simpa [neg3, unit114, neg5] using c580
  have unit115 : (z 115 = true) := by
    simpa [unit114, neg4, neg7] using c574
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c510
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit54, unit55] using c110
  have unit52 : (z 52 = true) := by
    simpa [unit53, unit54] using c57
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, neg4] using c626
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit166, neg3, neg2] using c636
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit53, unit52, neg21] using c12
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, neg2] using c684
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit166, unit64, unit114] using c622
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, neg1] using c792
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit116, unit115] using c668
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit150 : ¬ (z 150 = true) := by
    simpa [neg24, unit100, neg23] using c2422
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, neg22] using c2416
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit116] using c717
  have unit169 : ¬ (z 169 = true) := by
    simpa [unit117, unit167, unit168] using c728
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit148 : (z 148 = true) := by
    simpa [neg25, unit150] using c2317
  have unit97 : (z 97 = true) := by
    simpa [unit99, unit100] using c2629
  have unit221 : ¬ (z 221 = true) := by
    simpa [unit169, unit219, unit220] using c786
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit169, unit168] using c776
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit119 : (z 119 = true) := by
    simpa [unit169, unit117, unit67] using c769
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg26, neg16, unit148] using c2222
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit221, unit220] using c834
  have unit223 : (z 223 = true) := by
    simpa [unit222, unit221] using c883
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit169] using c825
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit120 : (z 120 = true) := by
    simpa [unit68, unit119, unit118] using c821
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit275 : ¬ (z 275 = true) := by
    simpa [neg27, unit223, unit273] using c946
  have unit121 : (z 121 = true) := by
    simpa [unit69, unit120, unit119] using c871
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit172 : (z 172 = true) := by
    simpa [unit222, unit170, unit120] using c877
  have unit94 : (z 94 = true) := by
    simpa [unit95, unit96] using c2159
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit121] using c915
  have unit224 : (z 224 = true) := by
    simpa [unit274, unit222, unit172] using c935
  have unit173 : (z 173 = true) := by
    simpa [unit172, unit223, unit171] using c932
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, neg15] using c2116
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit123 : (z 123 = true) := by
    simpa [unit122, unit173, unit121] using c974
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c960
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit275, unit173, unit223] using c988
  have unit143 : (z 143 = true) := by
    simpa [unit93, neg14, neg15] using c2070
  have unit142 : (z 142 = true) := by
    simpa [unit92, unit143, neg14] using c2020
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit175 : ¬ (z 175 = true) := by
    simpa [unit225, unit123, unit173] using c1030
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit174, unit122] using c1024
  have unit73 : (z 73 = true) := by
    simpa [unit72, unit71] using c1009
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit141 : (z 141 = true) := by
    simpa [unit142, neg11, unit143] using c1973
  have unit192 : (z 192 = true) := by
    simpa [neg12, neg13, unit142] using c1977
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit175, unit174] using c1076
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit72, unit73, unit124] using c1065
  have unit125 : ¬ (z 125 = true) := by
    simpa [unit175, unit73, unit123] using c1072
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit242 : (z 242 = true) := by
    simpa [neg9, neg12, unit192] using c1935
  have unit191 : (z 191 = true) := by
    simpa [unit192, neg10, neg11] using c1931
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit177 : (z 177 = true) := by
    simpa [unit176, unit175] using c1125
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit176, unit226, unit227] using c1136
  have unit75 : ¬ (z 75 = true) := by
    simpa [unit74, unit73] using c1110
  have unit126 : ¬ (z 126 = true) := by
    simpa [unit125, unit124] using c1118
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg8, unit191, neg10] using c1888
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit76 : (z 76 = true) := by
    simpa [unit75, unit74] using c1159
  have unit178 : ¬ (z 178 = true) := by
    simpa [unit126, unit176, unit177] using c1178
  have unit127 : (z 127 = true) := by
    simpa [unit126, unit125] using c1167
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit241, unit139, unit191] using c1830
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit230 : (z 230 = true) := by
    simpa [unit229, unit228] using c1233
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit75, unit76, unit127] using c1215
  have unit128 : (z 128 = true) := by
    simpa [unit178, unit126, unit76] using c1219
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit178, unit177] using c1226
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit77, unit76] using c1260
  have unit129 : (z 129 = true) := by
    simpa [unit77, unit128, unit127] using c1271
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit179, unit229, unit230] using c1286
  have unit180 : (z 180 = true) := by
    simpa [unit179, unit178] using c1275
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit136 : (z 136 = true) := by
    simpa [unit86, unit137, unit138] using c1720
  have unit135 : (z 135 = true) := by
    simpa [unit136, unit187, unit137] using c1673
  have unit130 : (z 130 = true) := by
    simpa [unit78, unit129, unit128] using c1321
  have unit181 : (z 181 = true) := by
    simpa [unit231, unit179, unit129] using c1327
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit186 : (z 186 = true) := by
    simpa [unit238, unit188, unit136] using c1677
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit237, unit135, unit187] using c1630
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit232, unit130, unit180] using c1380
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit185, unit186] using c1576
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit182, unit181] using c1426
  simpa [unit183, unit182, unit184] using c1475

theorem derive51_3144 (z : ℕ → Bool)
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c3130 : (z 147 = true) ∨ ¬ (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c3136 : (z 196 = true) ∨ ¬ (z 267 = true) ∨ (z 266 = true) ∨ ¬ (z 214 = true) ∨ (z 213 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2179 : (z 146 = true) ∨ (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 196 = true))
    (c2173 : (z 145 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 147 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2130 : (z 247 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 197 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c3141 : (z 113 = true) ∨ ¬ (z 146 = true) ∨ (z 213 = true) ∨ (z 212 = true) ∨ ¬ (z 161 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c3142 : ¬ (z 110 = true) ∨ (z 160 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true))
    (c378 : (z 110 = true) ∨ (z 160 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 162 = true))
    (c426 : (z 162 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c475 : (z 163 = true) ∨ (z 162 = true) ∨ (z 164 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c527 : (z 215 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 113 = true))
    (c538 : (z 266 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c3143 : ¬ (z 109 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 217 = true) ∨ (z 216 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 164 = true) ∨ (z 110 = true) ∨ ¬ (z 113 = true) ∨ (z 293 = true) ∨ (z 294 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true) ∨ (z 244 = true) ∨ (z 194 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 146 = true) ∨ (z 159 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ (z 198 = true) ∨ (z 307 = true))
    (c271 : (z 57 = true) ∨ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true))
    (c367 : (z 110 = true) ∨ (z 109 = true) ∨ (z 111 = true))
    (c3137 : ¬ (z 148 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 152 = true) ∨ (z 149 = true) ∨ (z 198 = true))
    (c468 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c472 : (z 163 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 113 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2221 : (z 96 = true) ∨ (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 146 = true))
    (c420 : (z 60 = true) ∨ (z 110 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 112 = true))
    (c524 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 112 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2370 : (z 99 = true) ∨ (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 151 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c580 : (z 216 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 164 = true) ∨ ¬ (z 166 = true))
    (c574 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 113 = true))
    (c2366 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 98 = true))
    (c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c675 : (z 167 = true) ∨ (z 166 = true) ∨ (z 168 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c621 : (z 64 = true) ∨ (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 114 = true))
    (c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true))
    (c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c2160 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c2072 : (z 195 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 145 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true))
    (c2018 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c1967 : (z 142 = true) ∨ (z 141 = true) ∨ (z 143 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c880 : (z 222 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 172 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1919 : (z 192 = true) ∨ (z 140 = true) ∨ (z 142 = true) ∨ ¬ (z 90 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c959 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c971 : (z 71 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c1937 : (z 192 = true) ∨ (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 242 = true))
    (c1926 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1877 : (z 242 = true) ∨ (z 190 = true) ∨ (z 192 = true) ∨ ¬ (z 140 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c975 : (z 173 = true) ∨ (z 172 = true) ∨ (z 174 = true))
    (c1027 : (z 225 = true) ∨ (z 173 = true) ∨ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1024 : (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 122 = true))
    (c1015 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 73 = true))
    (c1884 : (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1827 : (z 241 = true) ∨ (z 189 = true) ∨ (z 191 = true) ∨ ¬ (z 139 = true))
    (c1034 : (z 225 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1083 : (z 226 = true) ∨ (z 225 = true) ∨ (z 227 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1080 : (z 226 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 176 = true))
    (c1060 : (z 73 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true))
    (c1833 : (z 241 = true) ∨ (z 240 = true) ∨ (z 242 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c1781 : (z 188 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 190 = true))
    (c1785 : (z 291 = true) ∨ (z 239 = true) ∨ (z 241 = true) ∨ ¬ (z 189 = true))
    (c1092 : (z 277 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 278 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1136 : (z 176 = true) ∨ (z 226 = true) ∨ ¬ (z 227 = true) ∨ ¬ (z 228 = true))
    (c1121 : (z 74 = true) ∨ (z 126 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 124 = true))
    (c1109 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c1796 : (z 309 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1738 : (z 290 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c1141 : (z 278 = true) ∨ (z 277 = true) ∨ (z 279 = true))
    (c1175 : (z 177 = true) ∨ (z 176 = true) ∨ (z 178 = true))
    (c2612 : (z 228 = true) ∨ ¬ (z 229 = true) ∨ (z 226 = true))
    (c1194 : (z 228 = true) ∨ (z 278 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 280 = true))
    (c1172 : (z 177 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 127 = true))
    (c1165 : (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 76 = true))
    (c1210 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c1680 : (z 238 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c1235 : (z 280 = true) ∨ (z 228 = true) ∨ (z 230 = true) ∨ ¬ (z 178 = true))
    (c1242 : (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 281 = true))
    (c1291 : (z 281 = true) ∨ (z 280 = true) ∨ (z 282 = true))
    (c1228 : (z 127 = true) ∨ (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 179 = true))
    (c1218 : (z 127 = true) ∨ ¬ (z 126 = true) ∨ ¬ (z 128 = true))
    (c1259 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1286 : (z 179 = true) ∨ (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 231 = true))
    (c1319 : (z 180 = true) ∨ (z 128 = true) ∨ (z 130 = true) ∨ ¬ (z 78 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1325 : (z 180 = true) ∨ (z 179 = true) ∨ (z 181 = true))
    (c1344 : (z 231 = true) ∨ (z 281 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 283 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1377 : (z 232 = true) ∨ (z 180 = true) ∨ (z 182 = true) ∨ ¬ (z 130 = true))
    (c1529 : (z 133 = true) ∨ (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 183 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1432 : (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 181 = true))
    : ¬ (z 151 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19, neg20⟩
  have unit152 : (z 152 = true) := by
    simpa [neg1, neg15, neg16] using c2478
  have unit246 : (z 246 = true) := by
    simpa [neg19, neg5] using c2133
  have unit211 : (z 211 = true) := by
    simpa [neg8, neg9] using c283
  have unit308 : (z 308 = true) := by
    simpa [neg20] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg20, unit308] using c46
  have unit153 : (z 153 = true) := by
    simpa [unit152, neg15, neg0] using c2474
  have unit103 : (z 103 = true) := by
    simpa [unit153, neg16, unit152] using c2524
  have unit104 : (z 104 = true) := by
    simpa [unit103, neg14, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, neg13, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, neg12, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, neg11, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, neg10, unit106] using c224
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg9, unit107, neg11] using c230
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg8, unit108, neg10] using c280
  have unit161 : (z 161 = true) := by
    simpa [unit159, neg10] using c2737
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit160, neg8, unit211] using c336
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg7, unit161, unit211] using c388
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit211] using c3093
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, neg7, neg6] using c444
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg20, unit214, neg6] using c496
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit147 : (z 147 = true) := by
    simpa [unit267, unit266, unit214, unit213, unit161, unit160, unit159, unit108, unit107, unit106, unit105, unit104, unit103, unit153, neg0, unit152, neg2, neg3, unit246, neg4, neg17, neg18, neg19, neg20] using c3130
  have unit196 : (z 196 = true) := by
    simpa [unit267, unit266, unit214, unit213, unit161, unit160, unit159, unit108, unit107, unit106, unit105, unit104, unit103, unit153, neg0, unit152, neg1, neg2, neg3, neg4, neg5, neg17, neg18, neg19, neg20] using c3136
  have unit146 : (z 146 = true) := by
    simpa [neg4, neg3, unit196] using c2179
  have unit145 : (z 145 = true) := by
    simpa [unit146, neg3, unit147] using c2173
  have unit144 : (z 144 = true) := by
    simpa [unit145, unit196, unit146] using c2123
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg19, unit145, neg3] using c2130
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg19, unit246] using c2087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, unit246] using c2034
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, neg18, neg17] using c1995
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, neg17] using c1946
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit113 : (z 113 = true) := by
    simpa [unit146, unit213, unit212, unit161, unit160, unit159, unit108, unit107, unit106, unit105, unit103, unit153, neg0, unit152, neg1, neg2, neg4] using c3141
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit159, unit108, unit107, unit104, neg0, unit152, neg2] using c3142
  have unit162 : ¬ (z 162 = true) := by
    simpa [unit110, unit160, unit161] using c378
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit162, unit161] using c426
  have unit164 : (z 164 = true) := by
    simpa [unit163, unit162] using c475
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, unit213, unit214] using c486
  have unit165 : (z 165 = true) := by
    simpa [unit215, unit163, unit113] using c527
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit266, unit164, unit214] using c538
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg20, unit217, unit267] using c646
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit109 : ¬ (z 109 = true) := by
    simpa [unit270, unit217, unit216, unit165, unit164, unit110, unit113, unit293, unit294, unit243, unit193, unit244, unit194, unit144, unit145, unit146, unit159, unit108, unit107, unit106, unit103, neg0, unit152, neg1, neg2, neg4, neg20] using c3143
  have unit57 : (z 57 = true) := by
    simpa [unit109, unit108, unit107] using c271
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit109] using c367
  have unit148 : ¬ (z 148 = true) := by
    simpa [unit57, unit146, unit106, unit103, neg0, unit152, neg2, neg4] using c3137
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit113] using c468
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit163, unit111, unit113] using c472
  have unit150 : (z 150 = true) := by
    simpa [neg2, unit148] using c2317
  have unit96 : (z 96 = true) := by
    simpa [unit148, unit147, unit146] using c2221
  have unit60 : (z 60 = true) := by
    simpa [unit110, unit111, unit112] using c420
  have unit114 : (z 114 = true) := by
    simpa [unit113, unit164, unit112] using c524
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg1, unit150, unit152] using c2422
  have unit99 : (z 99 = true) := by
    simpa [neg2, unit150, neg0] using c2370
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c460
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit216, unit114, unit164] using c580
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit165, unit113] using c574
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit100, unit99, unit150] using c2366
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c509
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit166, unit216, unit217] using c636
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit114] using c565
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c610
  have unit168 : (z 168 = true) := by
    simpa [unit167, unit166] using c675
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, unit217] using c684
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit147] using c2216
  have unit116 : (z 116 = true) := by
    simpa [unit64, unit115, unit114] using c621
  have unit117 : (z 117 = true) := by
    simpa [unit65, unit116, unit115] using c671
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c659
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit95, unit96] using c2160
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit168, unit116] using c724
  have unit169 : (z 169 = true) := by
    simpa [unit219, unit167, unit117] using c727
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit117] using c715
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c760
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c809
  have unit143 : ¬ (z 143 = true) := by
    simpa [unit195, unit93, unit145] using c2072
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit120] using c865
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit143, unit144] using c2018
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit143] using c1967
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit172 : ¬ (z 172 = true) := by
    simpa [unit222, unit120, unit170] using c880
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit122 : (z 122 = true) := by
    simpa [unit70, unit121, unit120] using c921
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c910
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit142, unit194, unit193] using c1979
  have unit140 : (z 140 = true) := by
    simpa [unit192, unit142, unit90] using c1919
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c959
  have unit123 : (z 123 = true) := by
    simpa [unit71, unit122, unit121] using c971
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit192, unit244, unit243] using c1937
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit192, unit193] using c1926
  have unit190 : (z 190 = true) := by
    simpa [unit242, unit192, unit140] using c1877
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit173, unit223, unit224] using c986
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit172] using c975
  have unit175 : (z 175 = true) := by
    simpa [unit225, unit173, unit123] using c1027
  have unit124 : (z 124 = true) := by
    simpa [unit123, unit174, unit122] using c1024
  have unit73 : ¬ (z 73 = true) := by
    simpa [unit71, unit72, unit123] using c1015
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit242, unit243] using c1884
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit189 : (z 189 = true) := by
    simpa [unit241, unit191, unit139] using c1827
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit225, unit224] using c1034
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit225] using c1083
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit226, unit124, unit174] using c1080
  have unit74 : ¬ (z 74 = true) := by
    simpa [unit73, unit72] using c1060
  have unit240 : (z 240 = true) := by
    simpa [unit241, unit242] using c1833
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit188 : (z 188 = true) := by
    simpa [unit189, unit240, unit190] using c1781
  have unit239 : (z 239 = true) := by
    simpa [unit291, unit241, unit189] using c1785
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit277, unit276] using c1092
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit176, unit175] using c1126
  have unit228 : ¬ (z 228 = true) := by
    simpa [unit176, unit226, unit227] using c1136
  have unit126 : (z 126 = true) := by
    simpa [unit74, unit125, unit124] using c1121
  have unit75 : (z 75 = true) := by
    simpa [unit74, unit73] using c1109
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit309, unit240, unit292] using c1796
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit188, unit138] using c1723
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit239, unit189] using c1731
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit290, unit188, unit240] using c1738
  have unit279 : (z 279 = true) := by
    simpa [unit278, unit277] using c1141
  have unit178 : (z 178 = true) := by
    simpa [unit177, unit176] using c1175
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit228, unit226] using c2612
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit228, unit278, unit279] using c1194
  have unit127 : ¬ (z 127 = true) := by
    simpa [unit177, unit75, unit125] using c1172
  have unit76 : ¬ (z 76 = true) := by
    simpa [unit74, unit75, unit126] using c1165
  have unit77 : ¬ (z 77 = true) := by
    simpa [unit76, unit75] using c1210
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit238, unit136, unit188] using c1680
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit230 : (z 230 = true) := by
    simpa [unit280, unit228, unit178] using c1235
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit280, unit279] using c1242
  have unit282 : (z 282 = true) := by
    simpa [unit281, unit280] using c1291
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit127, unit177, unit178] using c1228
  have unit128 : ¬ (z 128 = true) := by
    simpa [unit127, unit126] using c1218
  have unit78 : (z 78 = true) := by
    simpa [unit77, unit76] using c1259
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit186, unit84, unit136] using c1622
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit179, unit178] using c1276
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit179, unit229, unit230] using c1286
  have unit130 : (z 130 = true) := by
    simpa [unit180, unit128, unit78] using c1319
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit181 : (z 181 = true) := by
    simpa [unit180, unit179] using c1325
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit231, unit281, unit282] using c1344
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit231, unit230] using c1334
  have unit182 : (z 182 = true) := by
    simpa [unit232, unit180, unit130] using c1377
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit133, unit185, unit184] using c1529
  have unit233 : (z 233 = true) := by
    simpa [unit283, unit231, unit181] using c1385
  simpa [unit183, unit182, unit233, unit181] using c1432

theorem derive51_3145 (z : ℕ → Bool)
    (c2226 : (z 198 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2327 : (z 251 = true) ∨ (z 199 = true) ∨ (z 201 = true) ∨ ¬ (z 149 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c3144 : ¬ (z 151 = true) ∨ (z 202 = true) ∨ (z 149 = true) ∨ ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    : ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit199 : ¬ (z 199 = true) := by
    simpa [neg1, neg0] using c2226
  have unit200 : (z 200 = true) := by
    simpa [unit199, neg4] using c2325
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg3, unit199, neg4] using c2327
  have unit202 : ¬ (z 202 = true) := by
    simpa [neg4, unit200] using c2376
  have unit152 : (z 152 = true) := by
    simpa [unit202, neg14, neg15] using c2478
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit202, unit149, neg0, neg1, neg2, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19] using c3144
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit151, unit152] using c2418
  simpa [unit150, unit149, unit151] using c2367

theorem derive51_3146 (z : ℕ → Bool)
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c2225 : (z 198 = true) ∨ (z 197 = true) ∨ (z 199 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2478 : (z 152 = true) ∨ (z 202 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true))
    (c2375 : (z 201 = true) ∨ (z 200 = true) ∨ (z 202 = true))
    (c2329 : (z 149 = true) ∨ (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 199 = true))
    (c2278 : (z 148 = true) ∨ (z 198 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 200 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2324 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2422 : (z 202 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2474 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2372 : (z 201 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2524 : (z 103 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 152 = true))
    (c2359 : (z 99 = true) ∨ (z 98 = true) ∨ (z 100 = true))
    (c2409 : (z 100 = true) ∨ (z 99 = true) ∨ (z 101 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2465 : (z 100 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 102 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c2220 : (z 96 = true) ∨ (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c230 : (z 209 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 159 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2737 : (z 159 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c336 : (z 160 = true) ∨ (z 210 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 212 = true))
    (c388 : (z 263 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 213 = true))
    (c2087 : (z 195 = true) ∨ (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 245 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    (c2027 : (z 245 = true) ∨ (z 193 = true) ∨ (z 195 = true) ∨ ¬ (z 143 = true))
    (c2019 : (z 194 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c3093 : (z 212 = true) ∨ ¬ (z 211 = true) ∨ (z 214 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c2034 : (z 245 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 246 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c260 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c1983 : (z 244 = true) ∨ (z 243 = true) ∨ (z 245 = true))
    (c1995 : (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 294 = true))
    (c1935 : (z 294 = true) ∨ (z 242 = true) ∨ (z 244 = true) ∨ ¬ (z 192 = true))
    (c1931 : (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c271 : (z 57 = true) ∨ (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 107 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c1946 : (z 309 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 295 = true))
    (c1888 : (z 293 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 243 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c1891 : (z 293 = true) ∨ (z 292 = true) ∨ (z 294 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1845 : (z 241 = true) ∨ (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 291 = true))
    (c1830 : (z 241 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c374 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 109 = true))
    (c377 : (z 212 = true) ∨ (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 110 = true))
    (c421 : (z 60 = true) ∨ (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 110 = true))
    (c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c1792 : (z 291 = true) ∨ ¬ (z 290 = true) ∨ ¬ (z 292 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1725 : (z 188 = true) ∨ (z 187 = true) ∨ (z 189 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c1770 : (z 87 = true) ∨ (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 139 = true))
    (c430 : (z 213 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 161 = true) ∨ ¬ (z 163 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c471 : (z 61 = true) ∨ (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 111 = true))
    (c522 : (z 164 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 114 = true))
    (c515 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 63 = true))
    (c1741 : (z 290 = true) ∨ (z 289 = true) ∨ (z 291 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c486 : (z 163 = true) ∨ (z 213 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 215 = true))
    (c527 : (z 215 = true) ∨ (z 163 = true) ∨ (z 165 = true) ∨ ¬ (z 113 = true))
    (c568 : (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c578 : (z 114 = true) ∨ (z 164 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 166 = true))
    (c560 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c1695 : (z 238 = true) ∨ (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 288 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1679 : (z 136 = true) ∨ (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 186 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c534 : (z 215 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 216 = true))
    (c583 : (z 216 = true) ∨ (z 215 = true) ∨ (z 217 = true))
    (c617 : (z 115 = true) ∨ (z 114 = true) ∨ (z 116 = true))
    (c626 : (z 166 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c636 : (z 166 = true) ∨ (z 216 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 218 = true))
    (c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c1642 : (z 288 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 289 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c594 : (z 216 = true) ∨ (z 266 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 268 = true))
    (c646 : (z 307 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 269 = true))
    (c677 : (z 218 = true) ∨ (z 166 = true) ∨ (z 168 = true) ∨ ¬ (z 116 = true))
    (c2746 : ¬ (z 271 = true) ∨ (z 218 = true))
    (c684 : (z 218 = true) ∨ ¬ (z 217 = true) ∨ ¬ (z 219 = true))
    (c669 : (z 167 = true) ∨ (z 115 = true) ∨ (z 117 = true) ∨ ¬ (z 65 = true))
    (c665 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 66 = true))
    (c1591 : (z 287 = true) ∨ (z 286 = true) ∨ (z 288 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1587 : (z 185 = true) ∨ (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 235 = true))
    (c1569 : (z 185 = true) ∨ (z 133 = true) ∨ (z 135 = true) ∨ ¬ (z 83 = true))
    (c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true))
    (c691 : (z 269 = true) ∨ (z 268 = true) ∨ (z 270 = true))
    (c792 : (z 271 = true) ∨ ¬ (z 270 = true) ∨ ¬ (z 272 = true))
    (c733 : (z 219 = true) ∨ (z 218 = true) ∨ (z 220 = true))
    (c724 : (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 168 = true) ∨ ¬ (z 116 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c1534 : (z 235 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c1545 : (z 235 = true) ∨ (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 285 = true))
    (c1527 : (z 235 = true) ∨ (z 183 = true) ∨ (z 185 = true) ∨ ¬ (z 133 = true))
    (c1523 : (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 134 = true))
    (c1510 : (z 82 = true) ∨ ¬ (z 81 = true) ∨ ¬ (z 83 = true))
    (c841 : (z 272 = true) ∨ (z 271 = true) ∨ (z 273 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c782 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 168 = true))
    (c785 : (z 271 = true) ∨ (z 219 = true) ∨ (z 221 = true) ∨ ¬ (z 169 = true))
    (c815 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 69 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1480 : (z 234 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 184 = true))
    (c1492 : (z 285 = true) ∨ ¬ (z 284 = true) ∨ ¬ (z 286 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1459 : (z 81 = true) ∨ (z 80 = true) ∨ (z 82 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c838 : (z 272 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 220 = true) ∨ ¬ (z 222 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1441 : (z 284 = true) ∨ (z 283 = true) ∨ (z 285 = true))
    (c1422 : (z 182 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 132 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c894 : (z 222 = true) ∨ (z 272 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 274 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1384 : (z 232 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 233 = true))
    (c1395 : (z 232 = true) ∨ (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 282 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1368 : (z 130 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 131 = true))
    (c942 : (z 274 = true) ∨ ¬ (z 273 = true) ∨ ¬ (z 275 = true))
    (c991 : (z 275 = true) ∨ (z 274 = true) ∨ (z 276 = true))
    (c986 : (z 173 = true) ∨ (z 223 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 225 = true))
    (c1329 : (z 129 = true) ∨ (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 179 = true))
    (c1044 : (z 225 = true) ∨ (z 275 = true) ∨ ¬ (z 276 = true) ∨ ¬ (z 277 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c2615 : (z 282 = true) ∨ (z 277 = true) ∨ (z 229 = true) ∨ ¬ (z 283 = true))
    : (z 202 = true) ∨ (z 197 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ (z 201 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, neg15, neg16, neg17, neg18, neg19⟩
  have unit196 : (z 196 = true) := by
    simpa [neg1, neg3] using c2175
  have unit199 : (z 199 = true) := by
    simpa [neg3, neg1] using c2225
  have unit211 : (z 211 = true) := by
    simpa [neg7, neg8] using c283
  have unit308 : (z 308 = true) := by
    simpa [neg19] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg19, unit308] using c46
  have unit152 : (z 152 = true) := by
    simpa [neg0, neg14, neg15] using c2478
  have unit200 : (z 200 = true) := by
    simpa [neg4, neg0] using c2375
  have unit149 : (z 149 = true) := by
    simpa [neg4, unit200, unit199] using c2329
  have unit148 : (z 148 = true) := by
    simpa [neg3, unit199, unit200] using c2278
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit199, unit149] using c2273
  have unit150 : (z 150 = true) := by
    simpa [unit149, unit200, unit148] using c2324
  have unit151 : (z 151 = true) := by
    simpa [unit150, unit152] using c2418
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg0, unit150, unit152] using c2422
  have unit153 : (z 153 = true) := by
    simpa [unit152, neg14, unit151] using c2474
  have unit99 : ¬ (z 99 = true) := by
    simpa [neg4, unit149, unit151] using c2372
  have unit103 : (z 103 = true) := by
    simpa [unit153, neg15, unit152] using c2524
  have unit98 : (z 98 = true) := by
    simpa [unit99, unit100] using c2359
  have unit101 : (z 101 = true) := by
    simpa [unit100, unit99] using c2409
  have unit104 : (z 104 = true) := by
    simpa [unit103, neg13, unit153] using c20
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit100, unit101, unit152] using c2465
  have unit105 : (z 105 = true) := by
    simpa [unit104, neg12, unit103] using c72
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit106 : (z 106 = true) := by
    simpa [unit105, neg11, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, neg10, unit105] using c174
  have unit146 : (z 146 = true) := by
    simpa [unit96, unit147, unit148] using c2220
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c2209
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit108 : (z 108 = true) := by
    simpa [unit107, neg9, unit106] using c224
  have unit159 : ¬ (z 159 = true) := by
    simpa [neg8, unit107, neg10] using c230
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg1, unit95, unit147] using c2172
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, unit104] using c63
  have unit160 : ¬ (z 160 = true) := by
    simpa [neg7, unit108, neg9] using c280
  have unit161 : (z 161 = true) := by
    simpa [unit159, neg9] using c2737
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, neg1, unit196] using c2129
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit212 : ¬ (z 212 = true) := by
    simpa [unit160, neg7, unit211] using c336
  have unit213 : ¬ (z 213 = true) := by
    simpa [neg6, unit161, unit211] using c388
  have unit245 : ¬ (z 245 = true) := by
    simpa [unit195, neg18, neg2] using c2087
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit195, unit196] using c2076
  have unit193 : (z 193 = true) := by
    simpa [unit245, unit195, unit143] using c2027
  have unit142 : (z 142 = true) := by
    simpa [unit194, unit144, unit92] using c2019
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit214 : (z 214 = true) := by
    simpa [unit212, unit211] using c3093
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit213, neg6, neg5] using c444
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit245, neg2] using c2034
  have unit192 : (z 192 = true) := by
    simpa [unit244, unit194, unit142] using c1977
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, unit107] using c215
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit57, unit56] using c260
  have unit266 : ¬ (z 266 = true) := by
    simpa [neg19, unit214, neg5] using c496
  have unit243 : (z 243 = true) := by
    simpa [unit244, unit245] using c1983
  have unit294 : ¬ (z 294 = true) := by
    simpa [unit244, neg17, neg16] using c1995
  have unit242 : (z 242 = true) := by
    simpa [unit294, unit244, unit192] using c1935
  have unit191 : (z 191 = true) := by
    simpa [unit192, unit243, unit193] using c1931
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit109 : (z 109 = true) := by
    simpa [unit57, unit108, unit107] using c271
  have unit59 : (z 59 = true) := by
    simpa [unit58, unit57] using c309
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit309, unit243, neg16] using c1946
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit293, unit191, unit243] using c1888
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit110 : (z 110 = true) := by
    simpa [unit58, unit109, unit108] using c321
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, unit59, unit110] using c365
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit60, unit59] using c410
  have unit292 : (z 292 = true) := by
    simpa [unit293, unit294] using c1891
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit291 : ¬ (z 291 = true) := by
    simpa [unit241, unit293, unit292] using c1845
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit241, unit139, unit191] using c1830
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit111 : (z 111 = true) := by
    simpa [unit110, unit161, unit109] using c374
  have unit162 : (z 162 = true) := by
    simpa [unit212, unit160, unit110] using c377
  have unit112 : (z 112 = true) := by
    simpa [unit60, unit111, unit110] using c421
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit60] using c459
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit291, unit292] using c1792
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit189, unit190] using c1776
  have unit187 : (z 187 = true) := by
    simpa [unit188, unit189] using c1725
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit137 : (z 137 = true) := by
    simpa [unit87, unit138, unit139] using c1770
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit213, unit111, unit161] using c430
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit113 : (z 113 = true) := by
    simpa [unit61, unit112, unit111] using c471
  have unit114 : ¬ (z 114 = true) := by
    simpa [unit164, unit62, unit112] using c522
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit61, unit62, unit113] using c515
  have unit289 : (z 289 = true) := by
    simpa [unit290, unit291] using c1741
  have unit238 : ¬ (z 238 = true) := by
    simpa [unit188, unit240, unit239] using c1737
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit87, unit86, unit137] using c1716
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit188, unit86, unit138] using c1722
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit163, unit213, unit214] using c486
  have unit165 : (z 165 = true) := by
    simpa [unit215, unit163, unit113] using c527
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit114, unit113] using c568
  have unit166 : ¬ (z 166 = true) := by
    simpa [unit114, unit164, unit165] using c578
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit63, unit62] using c560
  have unit288 : ¬ (z 288 = true) := by
    simpa [unit238, unit290, unit289] using c1695
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit136, unit188, unit187] using c1679
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit215, unit214] using c534
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit215] using c583
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit114] using c617
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit166, unit165] using c626
  have unit218 : ¬ (z 218 = true) := by
    simpa [unit166, unit216, unit217] using c636
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c609
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit288, unit289] using c1642
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit186, unit187] using c1626
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit268 : ¬ (z 268 = true) := by
    simpa [unit216, unit266, unit267] using c594
  have unit269 : ¬ (z 269 = true) := by
    simpa [neg19, unit217, unit267] using c646
  have unit168 : (z 168 = true) := by
    simpa [unit218, unit166, unit116] using c677
  have unit271 : ¬ (z 271 = true) := by
    simpa [unit218] using c2746
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit218, unit217] using c684
  have unit117 : (z 117 = true) := by
    simpa [unit167, unit115, unit65] using c669
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit116] using c665
  have unit286 : (z 286 = true) := by
    simpa [unit287, unit288] using c1591
  have unit184 : (z 184 = true) := by
    simpa [unit185, unit186] using c1575
  have unit235 : ¬ (z 235 = true) := by
    simpa [unit185, unit237, unit236] using c1587
  have unit133 : (z 133 = true) := by
    simpa [unit185, unit135, unit83] using c1569
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit84, unit83, unit134] using c1566
  have unit270 : (z 270 = true) := by
    simpa [unit269, unit268] using c691
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit271, unit270] using c792
  have unit220 : (z 220 = true) := by
    simpa [unit219, unit218] using c733
  have unit118 : (z 118 = true) := by
    simpa [unit117, unit168, unit116] using c724
  have unit169 : (z 169 = true) := by
    simpa [unit219, unit167, unit117] using c727
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c710
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c759
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit235, unit236] using c1534
  have unit285 : ¬ (z 285 = true) := by
    simpa [unit235, unit287, unit286] using c1545
  have unit183 : (z 183 = true) := by
    simpa [unit235, unit185, unit133] using c1527
  have unit132 : (z 132 = true) := by
    simpa [unit133, unit184, unit134] using c1523
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit82, unit83] using c1510
  have unit273 : (z 273 = true) := by
    simpa [unit272, unit271] using c841
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit170 : (z 170 = true) := by
    simpa [unit169, unit220, unit168] using c782
  have unit221 : (z 221 = true) := by
    simpa [unit271, unit219, unit169] using c785
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit119] using c815
  have unit233 : (z 233 = true) := by
    simpa [unit234, unit235] using c1483
  have unit182 : ¬ (z 182 = true) := by
    simpa [unit234, unit132, unit184] using c1480
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit285, unit286] using c1492
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit183, unit133] using c1473
  have unit80 : (z 80 = true) := by
    simpa [unit81, unit82] using c1459
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit272, unit170, unit220] using c838
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit121 : (z 121 = true) := by
    simpa [unit69, unit120, unit119] using c871
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, unit183] using c1426
  have unit232 : ¬ (z 232 = true) := by
    simpa [unit182, unit234, unit233] using c1437
  have unit283 : (z 283 = true) := by
    simpa [unit284, unit285] using c1441
  have unit130 : ¬ (z 130 = true) := by
    simpa [unit182, unit80, unit132] using c1422
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit274 : ¬ (z 274 = true) := by
    simpa [unit222, unit272, unit273] using c894
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit232, unit233] using c1384
  have unit282 : ¬ (z 282 = true) := by
    simpa [unit232, unit284, unit283] using c1395
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit232] using c1333
  have unit129 : ¬ (z 129 = true) := by
    simpa [unit130, unit131] using c1368
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit274, unit273] using c942
  have unit276 : (z 276 = true) := by
    simpa [unit275, unit274] using c991
  have unit225 : ¬ (z 225 = true) := by
    simpa [unit173, unit223, unit224] using c986
  have unit179 : ¬ (z 179 = true) := by
    simpa [unit129, unit181, unit180] using c1329
  have unit277 : ¬ (z 277 = true) := by
    simpa [unit225, unit275, unit276] using c1044
  have unit229 : ¬ (z 229 = true) := by
    simpa [unit179, unit231, unit230] using c1287
  simpa [unit282, unit277, unit229, unit283] using c2615

theorem derive51_3147 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3116 : (z 301 = true) ∨ (z 300 = true) ∨ ¬ (z 308 = true))
    (c2294 : (z 250 = true) ∨ (z 300 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 302 = true))
    (c2242 : (z 300 = true) ∨ ¬ (z 299 = true) ∨ ¬ (z 301 = true))
    (c2342 : (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 303 = true))
    (c2391 : (z 303 = true) ∨ (z 302 = true) ∨ (z 304 = true))
    (c2191 : (z 299 = true) ∨ (z 298 = true) ∨ (z 300 = true))
    (c3113 : (z 299 = true) ∨ ¬ (z 247 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3110 : (z 205 = true) ∨ ¬ (z 304 = true) ∨ (z 303 = true) ∨ (z 307 = true))
    (c2145 : (z 247 = true) ∨ (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 297 = true))
    (c2092 : (z 297 = true) ∨ ¬ (z 296 = true) ∨ ¬ (z 298 = true))
    (c2041 : (z 296 = true) ∨ (z 295 = true) ∨ (z 297 = true))
    (c3117 : ¬ (z 305 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2541 : (z 306 = true) ∨ (z 305 = true) ∨ (z 256 = true))
    (c39 : (z 307 = true) ∨ (z 306 = true) ∨ (z 257 = true) ∨ ¬ (z 205 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2567 : ¬ (z 254 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 302 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 306 = true))
    (c2433 : (z 253 = true) ∨ (z 252 = true) ∨ (z 254 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2691 : (z 203 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 204 = true) ∨ (z 250 = true) ∨ (z 253 = true) ∨ (z 303 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    (c28 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 204 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c188 : (z 259 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c283 : (z 210 = true) ∨ (z 209 = true) ∨ (z 211 = true))
    (c294 : (z 210 = true) ∨ (z 260 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 262 = true))
    (c346 : (z 307 = true) ∨ ¬ (z 211 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c3118 : ¬ (z 201 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2387 : (z 201 = true) ∨ (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 251 = true))
    (c3120 : ¬ (z 248 = true) ∨ (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2235 : (z 300 = true) ∨ (z 248 = true) ∨ (z 250 = true) ∨ ¬ (z 198 = true))
    (c2133 : (z 247 = true) ∨ (z 246 = true) ∨ (z 248 = true))
    (c3145 : ¬ (z 197 = true) ∨ (z 198 = true) ∨ (z 248 = true) ∨ (z 251 = true) ∨ (z 201 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c3146 : (z 202 = true) ∨ (z 197 = true) ∨ ¬ (z 246 = true) ∨ (z 198 = true) ∨ (z 201 = true) ∨ ¬ (z 264 = true) ∨ (z 263 = true) ∨ (z 210 = true) ∨ (z 209 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 295 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ (z 307 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2428 : (z 151 = true) ∨ (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 203 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c2317 : (z 149 = true) ∨ (z 148 = true) ∨ (z 150 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit301 : (z 301 = true) := by
    simpa [neg0, unit308] using c3116
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg1, neg0, unit301] using c2294
  have unit299 : ¬ (z 299 = true) := by
    simpa [neg0, unit301] using c2242
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit302, unit301] using c2342
  have unit304 : (z 304 = true) := by
    simpa [unit303, unit302] using c2391
  have unit298 : (z 298 = true) := by
    simpa [unit299, neg0] using c2191
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit299, neg0, neg1, neg2] using c3113
  have unit205 : (z 205 = true) := by
    simpa [unit304, unit303, neg2] using c3110
  have unit297 : ¬ (z 297 = true) := by
    simpa [unit247, unit299, unit298] using c2145
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit297, unit298] using c2092
  have unit295 : (z 295 = true) := by
    simpa [unit296, unit297] using c2041
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg0, neg1, neg2] using c3117
  have unit306 : ¬ (z 306 = true) := by
    simpa [unit305, unit304] using c2492
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg2, unit303, unit305] using c2443
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit256 : (z 256 = true) := by
    simpa [unit306, unit305] using c2541
  have unit257 : (z 257 = true) := by
    simpa [neg2, unit306, unit205] using c39
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit207] using c82
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit208 : (z 208 = true) := by
    simpa [unit207, unit258, unit206] using c140
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg1, unit253, unit302, unit255, unit205, unit306] using c2567
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit254] using c2433
  have unit204 : (z 204 = true) := by
    simpa [unit254, unit255, unit205] using c2536
  have unit203 : (z 203 = true) := by
    simpa [unit252, unit204, neg1, unit253, unit303] using c2691
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit255, unit203] using c2532
  have unit155 : (z 155 = true) := by
    simpa [unit154, unit205, unit204] using c28
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit259, unit157, unit207] using c188
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit211 : (z 211 = true) := by
    simpa [unit210, unit209] using c283
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit210, unit260, unit261] using c294
  have unit263 : ¬ (z 263 = true) := by
    simpa [neg2, unit211, unit261] using c346
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, neg1, neg2] using c3118
  have unit251 : ¬ (z 251 = true) := by
    simpa [unit201, unit253, unit252] using c2387
  have unit248 : ¬ (z 248 = true) := by
    simpa [neg0, neg1, neg2] using c3120
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg0, unit248, neg1] using c2235
  have unit246 : (z 246 = true) := by
    simpa [unit247, unit248] using c2133
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit198, unit248, unit251, unit201, unit264, unit263, unit210, unit209, unit158, unit157, unit156, unit155, unit154, unit203, unit204, unit295, unit296, unit247, neg2] using c3145
  have unit202 : (z 202 = true) := by
    simpa [unit197, unit246, unit198, unit201, unit264, unit263, unit210, unit209, unit158, unit157, unit156, unit155, unit154, unit203, unit204, unit295, unit296, unit247, neg2] using c3146
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, unit202] using c2376
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit254, unit202, unit204] using c2480
  have unit151 : (z 151 = true) := by
    simpa [unit201, unit202, unit203] using c2428
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg1, unit198, unit200] using c2277
  have unit150 : ¬ (z 150 = true) := by
    simpa [unit152, unit151, unit202] using c2424
  have unit149 : (z 149 = true) := by
    simpa [unit148, unit150] using c2317
  simpa [unit150, unit149, unit151] using c2368

theorem derive51_3148 (z : ℕ → Bool)
    (c2091 : (z 297 = true) ∨ (z 296 = true) ∨ (z 298 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2144 : (z 247 = true) ∨ (z 297 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 299 = true))
    : (z 297 = true) ∨ (z 296 = true) ∨ (z 247 = true) ∨ ¬ (z 300 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit298 : (z 298 = true) := by
    simpa [neg0, neg1] using c2091
  have unit299 : (z 299 = true) := by
    simpa [unit298, neg3] using c2192
  simpa [neg2, neg0, unit298, unit299] using c2144

theorem derive51_3149 (z : ℕ → Bool)
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2292 : (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 302 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2394 : (z 252 = true) ∨ (z 302 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 304 = true))
    (c2442 : (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 305 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2485 : (z 305 = true) ∨ (z 253 = true) ∨ (z 255 = true) ∨ ¬ (z 203 = true))
    (c2543 : (z 309 = true) ∨ (z 305 = true) ∨ (z 256 = true) ∨ ¬ (z 255 = true))
    (c2540 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 254 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg2, neg1] using c2434
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit302 : ¬ (z 302 = true) := by
    simpa [neg0, neg4] using c2292
  have unit303 : (z 303 = true) := by
    simpa [unit302, neg0] using c2341
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit252, unit302, unit303] using c2394
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit304, unit303] using c2442
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit304] using c2491
  have unit255 : (z 255 = true) := by
    simpa [unit305, neg2, neg3] using c2485
  have unit256 : (z 256 = true) := by
    simpa [unit309, unit305, unit255] using c2543
  have unit205 : (z 205 = true) := by
    simpa [unit255, unit306, neg1] using c2540
  have unit257 : (z 257 = true) := by
    simpa [unit256] using c3112
  simpa [neg5, unit205, unit306, unit257] using c42

theorem derive51_3151 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c2434 : (z 253 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2348 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 301 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2498 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 304 = true))
    (c2489 : (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 255 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c29 : (z 205 = true) ∨ (z 255 = true) ∨ (z 206 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c41 : (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 306 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit252 : ¬ (z 252 = true) := by
    simpa [neg1, neg0] using c2434
  have unit301 : (z 301 = true) := by
    simpa [neg0, neg1, neg2, unit300, neg4] using c3149
  have unit302 : (z 302 = true) := by
    simpa [neg3, unit301, unit300] using c2295
  have unit303 : (z 303 = true) := by
    simpa [unit302, unit308, unit301] using c2348
  have unit304 : (z 304 = true) := by
    simpa [unit252, unit303, unit302] using c2395
  have unit305 : (z 305 = true) := by
    simpa [neg1, unit304, unit303] using c2445
  have unit306 : (z 306 = true) := by
    simpa [unit305, unit308, unit304] using c2498
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg1, neg0, unit305] using c2489
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit255, neg0] using c2534
  have unit206 : (z 206 = true) := by
    simpa [unit205, unit255] using c29
  have unit256 : (z 256 = true) := by
    simpa [unit255, unit306, unit305] using c2545
  have unit257 : (z 257 = true) := by
    simpa [unit205, unit256, unit306] using c41
  have unit207 : ¬ (z 207 = true) := by
    simpa [unit205, unit206, unit257] using c87
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit256] using c2558
  simpa [unit207, unit259, unit258, unit257] using c145

theorem derive51_3152 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c146 : (z 309 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 259 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c192 : (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c241 : (z 260 = true) ∨ (z 259 = true) ∨ (z 261 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c289 : (z 209 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 211 = true))
    (c293 : (z 309 = true) ∨ (z 260 = true) ∨ (z 262 = true) ∨ ¬ (z 210 = true))
    (c334 : (z 211 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 212 = true))
    (c2895 : ¬ (z 262 = true) ∨ (z 218 = true))
    (c345 : (z 211 = true) ∨ (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 261 = true))
    (c395 : (z 212 = true) ∨ (z 264 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 262 = true))
    (c383 : (z 212 = true) ∨ (z 211 = true) ∨ (z 213 = true))
    (c439 : (z 212 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 214 = true))
    (c446 : (z 309 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 263 = true) ∨ ¬ (z 265 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c492 : (z 265 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c541 : (z 266 = true) ∨ (z 265 = true) ∨ (z 267 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit309, neg1, neg0] using c146
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit308, unit256] using c96
  have unit260 : ¬ (z 260 = true) := by
    simpa [unit259, unit258] using c192
  have unit208 : ¬ (z 208 = true) := by
    simpa [neg2, neg1, unit258] using c139
  have unit261 : (z 261 = true) := by
    simpa [unit260, unit259] using c241
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, neg1] using c184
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
    simpa [unit211, unit262, unit261] using c345
  have unit264 : (z 264 = true) := by
    simpa [unit212, unit263, unit262] using c395
  have unit213 : (z 213 = true) := by
    simpa [unit212, unit211] using c383
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit212, unit213, unit264] using c439
  have unit265 : ¬ (z 265 = true) := by
    simpa [unit309, unit213, unit263] using c446
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit265, unit264] using c492
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit265] using c541
  have unit217 : (z 217 = true) := by
    simpa [unit216, unit218] using c634
  simpa [unit215, unit216, unit267, unit217] using c589

theorem derive51_3153 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2431 : (z 201 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 203 = true))
    (c3151 : ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c81 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c143 : (z 309 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 207 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    : ¬ (z 203 = true) ∨ (z 201 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit253 : ¬ (z 253 = true) := by
    simpa [neg1, neg3, neg0] using c2431
  have unit254 : ¬ (z 254 = true) := by
    simpa [unit253, neg0, neg4, neg5] using c3151
  have unit255 : (z 255 = true) := by
    simpa [unit254, unit253] using c2483
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit254, neg2, neg3] using c2480
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit204, unit254, unit255] using c2536
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit205, unit255] using c30
  have unit207 : (z 207 = true) := by
    simpa [unit206, unit205] using c81
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit207, unit206, neg5] using c3152
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit259 : (z 259 = true) := by
    simpa [unit309, unit257, unit207] using c143
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit206, unit207, unit258] using c139
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit209 : ¬ (z 209 = true) := by
    simpa [unit208, unit207] using c184
  have unit210 : (z 210 = true) := by
    simpa [unit209, unit208] using c233
  have unit265 : (z 265 = true) := by
    simpa [unit208, unit259] using c2886
  have unit260 : (z 260 = true) := by
    simpa [unit208, unit259, unit258] using c195
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit266 : (z 266 = true) := by
    simpa [unit209, unit259, unit258, unit265] using c2723
  have unit261 : (z 261 = true) := by
    simpa [unit209, unit260, unit259] using c245
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit308, unit265] using c548
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit264, unit265] using c444
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg5, unit264, unit266] using c496
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, unit267] using c589
  simpa [unit217, unit216, unit218] using c634

theorem derive51_3154 (z : ℕ → Bool)
    (c2484 : (z 254 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2537 : (z 204 = true) ∨ (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 254 = true))
    : ¬ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit254 : (z 254 = true) := by
    simpa [neg2, neg0] using c2484
  simpa [neg3, neg1, neg0, unit254] using c2537

theorem derive51_3155 (z : ℕ → Bool)
    (c3154 : ¬ (z 255 = true) ∨ (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2487 : (z 203 = true) ∨ (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 253 = true))
    : (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true) ∨ (z 203 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg0, neg1, neg2] using c3154
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg0] using c2533
  simpa [neg3, unit255, unit254, neg1] using c2487

theorem derive51_3156 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c31 : (z 256 = true) ∨ (z 255 = true) ∨ (z 206 = true) ∨ ¬ (z 154 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    : (z 257 = true) ∨ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 154 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit206 : (z 206 = true) := by
    simpa [unit256, neg1, neg3] using c31
  have unit207 : (z 207 = true) := by
    simpa [neg0, unit258, unit259] using c144
  simpa [neg2, unit207, unit258, unit206] using c140

theorem derive51_3157 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3156 : (z 257 = true) ∨ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 154 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    : (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 154 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit257 : (z 257 = true) := by
    simpa [neg0, neg1, neg3] using c3156
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, neg2, unit257] using c42
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg0, neg2, unit256] using c35
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  simpa [unit206, neg2, unit207] using c82

theorem derive51_3158 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c36 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 255 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c88 : (z 207 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 205 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 205 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, neg3, neg0] using c42
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit306, unit308] using c2561
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit206 : (z 206 = true) := by
    simpa [neg3, unit256, neg1] using c36
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit206, neg0, neg3] using c88
  simpa [neg2, unit207, unit258, unit206] using c140

theorem derive51_3159 (z : ℕ → Bool)
    (c3157 : (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 154 = true) ∨ (z 307 = true))
    (c3158 : ¬ (z 257 = true) ∨ ¬ (z 255 = true) ∨ (z 208 = true) ∨ ¬ (z 205 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    : (z 208 = true) ∨ ¬ (z 205 = true) ∨ (z 307 = true) ∨ ¬ (z 154 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit255 : (z 255 = true) := by
    simpa [neg0, neg1, neg3, neg2] using c3157
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit255, neg0, neg1, neg2] using c3158
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit206 : ¬ (z 206 = true) := by
    simpa [unit256, neg3, unit255] using c34
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  simpa [unit206, neg1, unit207] using c82

theorem derive51_3160 (z : ℕ → Bool)
    (c3153 : ¬ (z 203 = true) ∨ (z 201 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c3155 : (z 205 = true) ∨ ¬ (z 253 = true) ∨ (z 204 = true) ∨ (z 203 = true))
    (c27 : (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 155 = true))
    (c74 : (z 155 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 156 = true))
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    (c3159 : (z 208 = true) ∨ ¬ (z 205 = true) ∨ (z 307 = true) ∨ ¬ (z 154 = true))
    : (z 201 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit203 : ¬ (z 203 = true) := by
    simpa [neg0, neg2, neg4, neg5, neg6] using c3153
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg4] using c2476
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit203, neg3] using c2427
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit205 : (z 205 = true) := by
    simpa [unit253, unit204, unit203] using c3155
  have unit155 : ¬ (z 155 = true) := by
    simpa [unit204, unit154, unit205] using c27
  have unit156 : ¬ (z 156 = true) := by
    simpa [unit155, unit154] using c74
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit155] using c125
  have unit208 : ¬ (z 208 = true) := by
    simpa [unit156, unit157, neg1] using c181
  simpa [unit208, unit205, neg6, unit154] using c3159

theorem derive51_3161 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c81 : (z 206 = true) ∨ (z 205 = true) ∨ (z 207 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c184 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 209 = true))
    (c143 : (z 309 = true) ∨ (z 257 = true) ∨ (z 259 = true) ∨ ¬ (z 207 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c233 : (z 209 = true) ∨ (z 208 = true) ∨ (z 210 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2886 : (z 265 = true) ∨ (z 208 = true) ∨ ¬ (z 259 = true))
    (c195 : (z 208 = true) ∨ (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true))
    (c296 : (z 309 = true) ∨ ¬ (z 210 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 262 = true))
    (c2723 : (z 209 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 265 = true) ∨ (z 266 = true))
    (c245 : (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 260 = true) ∨ ¬ (z 259 = true))
    (c342 : (z 262 = true) ∨ ¬ (z 261 = true) ∨ ¬ (z 263 = true))
    (c548 : (z 267 = true) ∨ ¬ (z 266 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 265 = true))
    (c391 : (z 263 = true) ∨ (z 262 = true) ∨ (z 264 = true))
    (c444 : (z 213 = true) ∨ (z 263 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 265 = true))
    (c496 : (z 307 = true) ∨ ¬ (z 214 = true) ∨ ¬ (z 264 = true) ∨ ¬ (z 266 = true))
    (c484 : (z 214 = true) ∨ ¬ (z 213 = true) ∨ ¬ (z 215 = true))
    (c533 : (z 215 = true) ∨ (z 214 = true) ∨ (z 216 = true))
    (c589 : (z 215 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 267 = true) ∨ ¬ (z 217 = true))
    (c634 : (z 217 = true) ∨ ¬ (z 216 = true) ∨ ¬ (z 218 = true))
    : (z 206 = true) ∨ (z 205 = true) ∨ (z 208 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit207 : (z 207 = true) := by
    simpa [neg0, neg1] using c81
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit207, neg0, neg3] using c3152
  have unit209 : ¬ (z 209 = true) := by
    simpa [neg2, unit207] using c184
  have unit259 : (z 259 = true) := by
    simpa [unit309, unit257, unit207] using c143
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit210 : (z 210 = true) := by
    simpa [unit209, neg2] using c233
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit265 : (z 265 = true) := by
    simpa [neg2, unit259] using c2886
  have unit260 : (z 260 = true) := by
    simpa [neg2, unit259, unit258] using c195
  have unit262 : ¬ (z 262 = true) := by
    simpa [unit309, unit210, unit260] using c296
  have unit266 : (z 266 = true) := by
    simpa [unit209, unit259, unit258, unit265] using c2723
  have unit261 : (z 261 = true) := by
    simpa [unit209, unit260, unit259] using c245
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit262, unit261] using c342
  have unit267 : (z 267 = true) := by
    simpa [unit266, unit308, unit265] using c548
  have unit264 : (z 264 = true) := by
    simpa [unit263, unit262] using c391
  have unit213 : (z 213 = true) := by
    simpa [unit263, unit264, unit265] using c444
  have unit214 : ¬ (z 214 = true) := by
    simpa [neg3, unit264, unit266] using c496
  have unit215 : ¬ (z 215 = true) := by
    simpa [unit214, unit213] using c484
  have unit216 : (z 216 = true) := by
    simpa [unit215, unit214] using c533
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit215, unit216, unit267] using c589
  simpa [unit217, unit216, unit218] using c634

theorem derive51_3162 (z : ℕ → Bool)
    (c2558 : ¬ (z 256 = true) ∨ ¬ (z 259 = true))
    (c2561 : ¬ (z 259 = true) ∨ (z 306 = true) ∨ ¬ (z 308 = true))
    (c38 : (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c2558
  have unit306 : (z 306 = true) := by
    simpa [neg0, neg2] using c2561
  simpa [unit256, unit306, neg1] using c38

theorem derive51_3164 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    : ¬ (z 257 = true) ∨ (z 208 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit308 : (z 308 = true) := by
    simpa [neg2] using c3104
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit308] using c3162
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, neg0] using c145
  have unit206 : (z 206 = true) := by
    simpa [neg0, unit207, neg2] using c3152
  simpa [neg1, unit207, unit258, unit206] using c140

theorem derive51_3165 (z : ℕ → Bool)
    (c3164 : ¬ (z 257 = true) ∨ (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c140 : (z 208 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 206 = true))
    (c82 : (z 206 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c3161 : (z 206 = true) ∨ (z 205 = true) ∨ (z 208 = true) ∨ (z 307 = true))
    : (z 208 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg0, neg1] using c3164
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : ¬ (z 206 = true) := by
    simpa [neg0, unit207, unit258] using c140
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit207] using c82
  simpa [unit206, unit205, neg0, neg1] using c3161

theorem derive51_3166 (z : ℕ → Bool)
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c284 : (z 210 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c3160 : (z 201 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2380 : (z 252 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2326 : (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 201 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2275 : (z 199 = true) ∨ (z 198 = true) ∨ (z 200 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c2518 : (z 153 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c2852 : (z 199 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 197 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c2472 : (z 203 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 153 = true))
    (c2509 : (z 102 = true) ∨ (z 101 = true) ∨ (z 52 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2227 : (z 249 = true) ∨ (z 197 = true) ∨ (z 199 = true) ∨ ¬ (z 147 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2459 : (z 101 = true) ∨ (z 100 = true) ∨ (z 102 = true))
    (c11 : (z 102 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 53 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2843 : (z 199 = true) ∨ (z 144 = true) ∨ (z 196 = true) ∨ (z 197 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2416 : (z 101 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 99 = true))
    (c2676 : (z 101 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true))
    (c2629 : (z 99 = true) ∨ (z 97 = true) ∨ ¬ (z 100 = true))
    (c2360 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 100 = true))
    (c58 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2266 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 96 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2842 : ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true))
    (c210 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c2218 : (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 148 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c2759 : ¬ (z 151 = true) ∨ ¬ (z 59 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 109 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c259 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c2167 : (z 146 = true) ∨ (z 145 = true) ∨ (z 147 = true))
    (c2121 : (z 94 = true) ∨ (z 146 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 144 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c2733 : ¬ (z 153 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 151 = true) ∨ (z 203 = true) ∨ (z 204 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 163 = true) ∨ (z 161 = true) ∨ ¬ (z 158 = true) ∨ (z 210 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c2927 : ¬ (z 190 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true) ∨ (z 243 = true) ∨ (z 242 = true) ∨ (z 197 = true) ∨ (z 250 = true) ∨ (z 200 = true))
    (c322 : (z 160 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 110 = true))
    (c360 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2116 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 93 = true))
    (c2060 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 94 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c476 : (z 163 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 164 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c409 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2009 : (z 92 = true) ∨ (z 91 = true) ∨ (z 93 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c417 : (z 111 = true) ∨ (z 110 = true) ∨ (z 112 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c469 : (z 163 = true) ∨ (z 111 = true) ∨ (z 113 = true) ∨ ¬ (z 61 = true))
    (c465 : (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 62 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1966 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 90 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c510 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c574 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 113 = true))
    (c559 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1859 : (z 89 = true) ∨ (z 88 = true) ∨ (z 90 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c615 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 65 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1816 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 87 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c671 : (z 65 = true) ∨ (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 115 = true))
    (c660 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1768 : (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 139 = true))
    (c1717 : (z 137 = true) ∨ (z 136 = true) ∨ (z 138 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    (c1709 : (z 86 = true) ∨ (z 85 = true) ∨ (z 87 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c721 : (z 66 = true) ∨ (z 118 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 116 = true))
    (c709 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c3028 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ (z 190 = true))
    (c1669 : (z 187 = true) ∨ (z 135 = true) ∨ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1666 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 84 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c774 : (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 117 = true))
    (c765 : (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 68 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1620 : (z 84 = true) ∨ (z 134 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 136 = true))
    (c1610 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 85 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c810 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1573 : (z 133 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 135 = true))
    (c1559 : (z 83 = true) ∨ (z 82 = true) ∨ (z 84 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c859 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1516 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 81 = true))
    (c1522 : (z 184 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c983 : (z 224 = true) ∨ (z 223 = true) ∨ (z 225 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c924 : (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 120 = true))
    (c915 : (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 71 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1460 : (z 81 = true) ∨ ¬ (z 80 = true) ∨ ¬ (z 82 = true))
    (c1468 : (z 132 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 133 = true))
    (c976 : (z 173 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c960 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c971 : (z 71 = true) ∨ (z 123 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 121 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1409 : (z 80 = true) ∨ (z 79 = true) ∨ (z 81 = true))
    (c1417 : (z 131 = true) ∨ (z 130 = true) ∨ (z 132 = true))
    (c1429 : (z 131 = true) ∨ (z 183 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 181 = true))
    (c1036 : (z 174 = true) ∨ (z 224 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 226 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1021 : (z 72 = true) ∨ (z 124 = true) ∨ ¬ (z 123 = true) ∨ ¬ (z 122 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1366 : (z 80 = true) ∨ ¬ (z 79 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 78 = true))
    (c1369 : (z 181 = true) ∨ (z 129 = true) ∨ (z 131 = true) ∨ ¬ (z 79 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c1376 : (z 181 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 182 = true))
    (c1084 : (z 226 = true) ∨ ¬ (z 225 = true) ∨ ¬ (z 227 = true))
    (c1074 : (z 125 = true) ∨ ¬ (z 124 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 123 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1320 : (z 78 = true) ∨ (z 128 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 130 = true))
    (c1327 : (z 231 = true) ∨ (z 179 = true) ∨ (z 181 = true) ∨ ¬ (z 129 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1130 : (z 227 = true) ∨ ¬ (z 125 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    (c1277 : (z 230 = true) ∨ (z 178 = true) ∨ (z 180 = true) ∨ ¬ (z 128 = true))
    (c1285 : (z 281 = true) ∨ (z 229 = true) ∨ (z 231 = true) ∨ ¬ (z 179 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    : (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg1] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit208 : (z 208 = true) := by
    simpa [neg7] using c3165
  have unit258 : (z 258 = true) := by
    simpa [neg1] using c2693
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg7, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, neg2, unit208] using c238
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit210, unit209] using c284
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit207 : (z 207 = true) := by
    simpa [neg1, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit306 : (z 306 = true) := by
    simpa [unit256, neg1] using c37
  have unit150 : (z 150 = true) := by
    simpa [neg3, neg4] using c2368
  have unit152 : (z 152 = true) := by
    simpa [neg4, neg5, unit150] using c2424
  have unit201 : (z 201 = true) := by
    simpa [neg2, unit152, neg4, neg5, neg6, neg7] using c3160
  have unit300 : (z 300 = true) := by
    simpa [neg6, neg7] using c3147
  have unit155 : (z 155 = true) := by
    simpa [neg0, unit206, unit207] using c84
  have unit255 : ¬ (z 255 = true) := by
    simpa [neg0, unit206] using c30
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, neg0] using c2533
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg5, unit254] using c2438
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [neg6, unit252] using c2333
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit252, unit150, neg5] using c2380
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg6, unit302, unit300] using c2295
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg6, unit251] using c2284
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit199 : ¬ (z 199 = true) := by
    simpa [unit200, unit201] using c2326
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg7] using c3149
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg6] using c2233
  have unit198 : (z 198 = true) := by
    simpa [unit199, unit200] using c2275
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg5] using c2476
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit153 : (z 153 = true) := by
    simpa [unit152, unit103] using c2518
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit204, unit152, unit103] using c2522
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit199, unit198, unit200, unit203, unit204, unit153, unit103] using c2852
  have unit159 : (z 159 = true) := by
    simpa [neg2, unit209, unit157] using c232
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit203, neg4, unit153] using c2472
  have unit52 : (z 52 = true) := by
    simpa [unit102, unit101] using c2509
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit249, unit197, unit199] using c2227
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit100 : (z 100 = true) := by
    simpa [unit101, unit102] using c2459
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit102, unit52, unit103] using c11
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit144 : (z 144 = true) := by
    simpa [unit199, unit196, unit197, unit249, unit200, unit203, unit204, unit153, unit103] using c2843
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit101, unit100, neg4] using c2416
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit101, unit100, unit103, unit106] using c2676
  have unit97 : (z 97 = true) := by
    simpa [unit99, unit100] using c2629
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit99, unit100] using c2360
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit53, unit52] using c58
  have unit108 : (z 108 = true) := by
    simpa [unit107, neg2, unit106] using c224
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit55 : (z 55 = true) := by
    simpa [unit54, unit56] using c159
  have unit148 : (z 148 = true) := by
    simpa [unit98, neg3, unit150] using c2320
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit98, unit97, unit148] using c2266
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, neg2] using c280
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit194, unit195, unit245, unit246, unit296, unit295] using c2842
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit56, unit55] using c210
  have unit146 : ¬ (z 146 = true) := by
    simpa [unit147, unit148] using c2218
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit59 : ¬ (z 59 = true) := by
    simpa [neg4, unit203, unit204, unit153, unit103, unit106, unit109] using c2759
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit58 : (z 58 = true) := by
    simpa [unit57, unit56] using c259
  have unit145 : (z 145 = true) := by
    simpa [unit146, unit147] using c2167
  have unit94 : (z 94 = true) := by
    simpa [unit146, unit145, unit144] using c2121
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit153, unit159, unit157, unit156, neg4, unit203, unit204, unit155, unit161, neg2, unit210] using c2733
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit195, unit194, unit193, unit243, unit242, unit197, neg6, unit200] using c2927
  have unit110 : ¬ (z 110 = true) := by
    simpa [unit160, unit58, unit108] using c322
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit59, unit58] using c360
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit95, unit94, unit145] using c2116
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit93, unit94] using c2060
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit213, unit161, unit163] using c427
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit163, unit162] using c476
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [neg7, unit293, unit241] using c1843
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit61 : (z 61 = true) := by
    simpa [unit60, unit59] using c409
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit93] using c2009
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit110] using c417
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit113 : (z 113 = true) := by
    simpa [unit163, unit111, unit61] using c469
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit60, unit61, unit112] using c465
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit92, unit91, unit142] using c1966
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit114 : (z 114 = true) := by
    simpa [unit62, unit113, unit112] using c521
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit62, unit61] using c510
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit243, unit141, unit193] using c1930
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit90, unit91] using c1910
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit166 : (z 166 = true) := by
    simpa [unit216, unit164, unit114] using c577
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit165, unit113] using c574
  have unit64 : (z 64 = true) := by
    simpa [unit63, unit62] using c559
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit88 : (z 88 = true) := by
    simpa [unit89, unit90] using c1859
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit166, unit114] using c624
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit217, unit115, unit165] using c630
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit63, unit64, unit115] using c615
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit190, unit88, unit140] using c1822
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit89, unit88, unit139] using c1816
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit117 : (z 117 = true) := by
    simpa [unit65, unit116, unit115] using c671
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit65, unit64] using c660
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit138, unit190, unit189] using c1779
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit138, unit139] using c1768
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit138] using c1717
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit87, unit88] using c1760
  have unit85 : (z 85 = true) := by
    simpa [unit86, unit87] using c1709
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit118 : (z 118 = true) := by
    simpa [unit66, unit117, unit116] using c721
  have unit67 : (z 67 = true) := by
    simpa [unit66, unit65] using c709
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit190] using c3028
  have unit135 : (z 135 = true) := by
    simpa [unit187, unit137, unit85] using c1669
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit86, unit85, unit136] using c1666
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit169, unit117] using c774
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit66, unit67, unit118] using c765
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit185 : (z 185 = true) := by
    simpa [unit237, unit187, unit135] using c1627
  have unit134 : (z 134 = true) := by
    simpa [unit84, unit135, unit136] using c1620
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit84, unit85] using c1610
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit68, unit67] using c810
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit133 : (z 133 = true) := by
    simpa [unit134, unit185, unit135] using c1573
  have unit82 : (z 82 = true) := by
    simpa [unit83, unit84] using c1559
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit70 : (z 70 = true) := by
    simpa [unit69, unit68] using c859
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit236, unit134, unit186] using c1580
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit81 : ¬ (z 81 = true) := by
    simpa [unit83, unit82, unit133] using c1516
  have unit132 : ¬ (z 132 = true) := by
    simpa [unit184, unit82, unit134] using c1522
  have unit225 : (z 225 = true) := by
    simpa [unit224, unit223] using c983
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit122 : (z 122 = true) := by
    simpa [unit121, unit172, unit120] using c924
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit69, unit70, unit121] using c915
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit80 : ¬ (z 80 = true) := by
    simpa [unit81, unit82] using c1460
  have unit131 : ¬ (z 131 = true) := by
    simpa [unit132, unit133] using c1468
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit173, unit172] using c976
  have unit72 : ¬ (z 72 = true) := by
    simpa [unit71, unit70] using c960
  have unit123 : (z 123 = true) := by
    simpa [unit71, unit122, unit121] using c971
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit79 : (z 79 = true) := by
    simpa [unit80, unit81] using c1409
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit132] using c1417
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit131, unit183, unit182] using c1429
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit174, unit224, unit225] using c1036
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit124 : (z 124 = true) := by
    simpa [unit72, unit123, unit122] using c1021
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit282 : (z 282 = true) := by
    simpa [neg7, unit284, unit232] using c1393
  have unit78 : ¬ (z 78 = true) := by
    simpa [unit80, unit79, unit130] using c1366
  have unit129 : (z 129 = true) := by
    simpa [unit181, unit131, unit79] using c1369
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit180 : ¬ (z 180 = true) := by
    simpa [unit181, unit182] using c1376
  have unit227 : ¬ (z 227 = true) := by
    simpa [unit226, unit225] using c1084
  have unit125 : (z 125 = true) := by
    simpa [unit124, unit175, unit123] using c1074
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit128 : (z 128 = true) := by
    simpa [unit78, unit129, unit130] using c1320
  have unit179 : (z 179 = true) := by
    simpa [unit231, unit181, unit129] using c1327
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit177 : ¬ (z 177 = true) := by
    simpa [unit227, unit125, unit175] using c1130
  have unit178 : (z 178 = true) := by
    simpa [unit230, unit180, unit128] using c1277
  have unit229 : (z 229 = true) := by
    simpa [unit281, unit231, unit179] using c1285
  simpa [unit177, unit178, unit229, unit179] using c1231

theorem derive51_3167 (z : ℕ → Bool)
    (c125 : (z 156 = true) ∨ (z 155 = true) ∨ (z 157 = true))
    (c181 : (z 156 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 158 = true))
    : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit157 : (z 157 = true) := by
    simpa [neg0, neg1] using c125
  simpa [neg0, unit157, neg3, neg2] using c181

theorem derive51_3168 (z : ℕ → Bool)
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c3166 : (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c3167 : (z 156 = true) ∨ (z 155 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true))
    (c176 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 158 = true))
    (c131 : (z 155 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 157 = true))
    : (z 257 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit208 : (z 208 = true) := by
    simpa [neg6] using c3165
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [neg0, unit258, unit259] using c144
  have unit205 : (z 205 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5, neg6] using c3166
  have unit155 : ¬ (z 155 = true) := by
    simpa [neg0, unit205, unit207] using c86
  have unit156 : (z 156 = true) := by
    simpa [unit155, neg1, unit208] using c3167
  have unit157 : (z 157 = true) := by
    simpa [unit156, neg1] using c176
  simpa [unit155, unit156, unit207, unit157] using c131

theorem derive51_3169 (z : ℕ → Bool)
    (c2480 : (z 254 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2538 : (z 306 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    : ¬ (z 204 = true) ∨ (z 306 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit254 : (z 254 = true) := by
    simpa [neg3, neg4, neg0] using c2480
  simpa [neg1, neg0, unit254, neg2] using c2538

theorem derive51_3170 (z : ℕ → Bool)
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3160 : (z 201 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3168 : (z 257 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c3169 : ¬ (z 204 = true) ∨ (z 306 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    : ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit150 : (z 150 = true) := by
    simpa [neg1, neg2] using c2368
  have unit152 : (z 152 = true) := by
    simpa [neg2, neg3, unit150] using c2424
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit201 : (z 201 = true) := by
    simpa [neg0, unit152, neg2, neg3, neg4, neg5] using c3160
  have unit257 : (z 257 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4, neg5] using c3168
  have unit259 : ¬ (z 259 = true) := by
    simpa [unit257, unit308] using c3162
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [unit257, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, unit257] using c145
  have unit206 : (z 206 = true) := by
    simpa [unit257, unit207, neg5] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, unit257, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg5, unit205, unit257] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit306, unit205, unit152, neg3] using c3169
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, unit205] using c2536
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit254, neg3] using c2482
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit203, neg3, unit201] using c2432
  simpa [unit203, unit253, unit254, unit255] using c2486

theorem derive51_3171 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c3169 : ¬ (z 204 = true) ∨ (z 306 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2482 : (z 204 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit308] using c3162
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, neg0] using c145
  have unit206 : (z 206 = true) := by
    simpa [neg0, unit207, neg4] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, neg0, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, unit205, neg0] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit306, unit205, neg1, neg2] using c3169
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, unit205] using c2536
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit204, unit254, neg2] using c2482
  have unit253 : (z 253 = true) := by
    simpa [unit203, unit254, unit255] using c2486
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit203, neg2, unit253] using c2432
  have unit303 : (z 303 = true) := by
    simpa [neg4, unit305, unit253] using c2443
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit304, unit254] using c2439
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, neg2] using c2376
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  simpa [unit200, neg3, unit251, unit252] using c2336

theorem derive51_3172 (z : ℕ → Bool)
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2534 : (z 255 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 205 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2483 : (z 254 = true) ∨ (z 253 = true) ∨ (z 255 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2435 : (z 304 = true) ∨ (z 252 = true) ∨ (z 254 = true) ∨ ¬ (z 202 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2393 : (z 309 = true) ∨ (z 302 = true) ∨ (z 304 = true) ∨ ¬ (z 252 = true))
    (c2339 : (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 252 = true))
    : (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c3112
  have unit306 : (z 306 = true) := by
    simpa [unit256, neg2] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [neg0, unit256, unit306] using c2545
  have unit254 : ¬ (z 254 = true) := by
    simpa [neg0, neg1] using c2534
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit253 : (z 253 = true) := by
    simpa [unit254, neg0] using c2483
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit252 : (z 252 = true) := by
    simpa [unit304, unit254, neg3] using c2435
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  have unit302 : (z 302 = true) := by
    simpa [neg5, unit304, unit252] using c2393
  simpa [neg4, unit251, unit302, unit252] using c2339

theorem derive51_3173 (z : ℕ → Bool)
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c86 : (z 257 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 207 = true))
    (c3172 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c34 : (z 256 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c21 : (z 154 = true) ∨ (z 204 = true) ∨ (z 155 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2532 : (z 154 = true) ∨ ¬ (z 204 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 203 = true))
    : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit258 : (z 258 = true) := by
    simpa [neg2] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg2] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [neg2, unit258, unit259] using c144
  have unit155 : ¬ (z 155 = true) := by
    simpa [neg2, neg0, unit207] using c86
  have unit255 : (z 255 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5] using c3172
  have unit154 : ¬ (z 154 = true) := by
    simpa [unit256, unit255, neg1] using c34
  have unit204 : (z 204 = true) := by
    simpa [unit154, unit155] using c21
  have unit203 : (z 203 = true) := by
    simpa [neg3, unit204] using c2476
  simpa [unit154, unit204, unit255, unit203] using c2532

theorem derive51_3174 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2368 : (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true))
    (c2424 : (z 152 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 150 = true))
    (c3170 : ¬ (z 158 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3171 : ¬ (z 257 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    : ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit150 : (z 150 = true) := by
    simpa [neg0, neg1] using c2368
  have unit152 : (z 152 = true) := by
    simpa [neg1, neg2, unit150] using c2424
  have unit158 : ¬ (z 158 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3170
  have unit257 : ¬ (z 257 = true) := by
    simpa [unit152, neg2, neg3, neg4] using c3171
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg2, neg3, unit309] using c3173
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg2] using c2476
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  simpa [unit158, unit157, unit208, unit156] using c182

theorem derive51_3175 (z : ℕ → Bool)
    (c3174 : ¬ (z 149 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2427 : (z 253 = true) ∨ (z 201 = true) ∨ (z 203 = true) ∨ ¬ (z 151 = true))
    (c2378 : (z 150 = true) ∨ (z 200 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 202 = true))
    (c2373 : (z 149 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 201 = true) ∨ ¬ (z 151 = true))
    : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit149 : ¬ (z 149 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3174
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit258 : (z 258 = true) := by
    simpa [neg0] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [neg0] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit306 : (z 306 = true) := by
    simpa [unit256, neg0] using c37
  have unit207 : (z 207 = true) := by
    simpa [neg0, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, neg0, neg2, neg3, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg3, unit252] using c2335
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit201 : (z 201 = true) := by
    simpa [unit253, unit203, neg1] using c2427
  have unit150 : (z 150 = true) := by
    simpa [unit200, unit201, neg2] using c2378
  simpa [unit149, unit150, unit201, neg1] using c2373

theorem derive51_3176 (z : ℕ → Bool)
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2536 : (z 204 = true) ∨ (z 254 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 205 = true))
    (c2486 : (z 203 = true) ∨ (z 253 = true) ∨ ¬ (z 254 = true) ∨ ¬ (z 255 = true))
    (c2443 : (z 307 = true) ∨ (z 303 = true) ∨ (z 305 = true) ∨ ¬ (z 253 = true))
    (c2439 : (z 252 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 254 = true))
    (c2432 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 201 = true))
    (c2389 : (z 251 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 253 = true))
    (c2376 : (z 201 = true) ∨ ¬ (z 200 = true) ∨ ¬ (z 202 = true))
    (c2336 : (z 200 = true) ∨ (z 250 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 252 = true))
    : (z 203 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg1, unit308] using c3162
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [neg1, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, neg1] using c145
  have unit206 : (z 206 = true) := by
    simpa [neg1, unit207, neg4] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, neg1, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg4, unit205, neg1] using c42
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit204 : ¬ (z 204 = true) := by
    simpa [neg0, neg2] using c2476
  have unit254 : (z 254 = true) := by
    simpa [unit204, unit255, unit205] using c2536
  have unit253 : (z 253 = true) := by
    simpa [neg0, unit254, unit255] using c2486
  have unit303 : (z 303 = true) := by
    simpa [neg4, unit305, unit253] using c2443
  have unit252 : (z 252 = true) := by
    simpa [unit253, unit304, unit254] using c2439
  have unit201 : ¬ (z 201 = true) := by
    simpa [neg0, neg2, unit253] using c2432
  have unit251 : (z 251 = true) := by
    simpa [unit252, unit303, unit253] using c2389
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit201, neg2] using c2376
  simpa [unit200, neg3, unit251, unit252] using c2336

theorem derive51_3177 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c3162 : ¬ (z 259 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c96 : (z 258 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 256 = true))
    (c145 : (z 207 = true) ∨ (z 259 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 257 = true))
    (c3152 : ¬ (z 257 = true) ∨ ¬ (z 207 = true) ∨ (z 206 = true) ∨ (z 307 = true))
    (c87 : (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 207 = true))
    (c42 : (z 307 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 257 = true))
    (c35 : (z 255 = true) ∨ ¬ (z 205 = true) ∨ ¬ (z 256 = true) ∨ ¬ (z 206 = true))
    (c2542 : (z 306 = true) ∨ ¬ (z 305 = true) ∨ ¬ (z 256 = true))
    (c2491 : (z 305 = true) ∨ (z 304 = true) ∨ (z 306 = true))
    (c3176 : (z 203 = true) ∨ ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2488 : (z 305 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 253 = true) ∨ ¬ (z 255 = true))
    (c2445 : (z 253 = true) ∨ (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 303 = true))
    (c2392 : (z 303 = true) ∨ ¬ (z 302 = true) ∨ ¬ (z 304 = true))
    (c2341 : (z 302 = true) ∨ (z 301 = true) ∨ (z 303 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit259 : ¬ (z 259 = true) := by
    simpa [neg0, unit308] using c3162
  have unit256 : (z 256 = true) := by
    simpa [unit259] using c2557
  have unit258 : (z 258 = true) := by
    simpa [neg0, unit308, unit256] using c96
  have unit207 : (z 207 = true) := by
    simpa [unit259, unit258, neg0] using c145
  have unit206 : (z 206 = true) := by
    simpa [neg0, unit207, neg3] using c3152
  have unit205 : (z 205 = true) := by
    simpa [unit206, neg0, unit207] using c87
  have unit306 : ¬ (z 306 = true) := by
    simpa [neg3, unit205, neg0] using c42
  have unit255 : (z 255 = true) := by
    simpa [unit205, unit256, unit206] using c35
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit306, unit256] using c2542
  have unit304 : (z 304 = true) := by
    simpa [unit305, unit306] using c2491
  have unit203 : (z 203 = true) := by
    simpa [neg0, neg1, neg2, neg3] using c3176
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit305, unit203, unit255] using c2488
  have unit303 : ¬ (z 303 = true) := by
    simpa [unit253, unit305, unit304] using c2445
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit303, unit304] using c2392
  have unit301 : (z 301 = true) := by
    simpa [unit302, unit303] using c2341
  simpa [neg2, unit302, unit301, unit300] using c2295

theorem derive51_3178 (z : ℕ → Bool)
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2367 : (z 150 = true) ∨ (z 149 = true) ∨ (z 151 = true))
    (c2417 : (z 151 = true) ∨ (z 150 = true) ∨ (z 152 = true))
    (c2846 : (z 150 = true) ∨ (z 151 = true) ∨ (z 148 = true) ∨ (z 200 = true) ∨ (z 204 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c2273 : (z 147 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 149 = true))
    (c2522 : (z 204 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 103 = true))
    (c2470 : (z 101 = true) ∨ (z 151 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 153 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2321 : (z 98 = true) ∨ (z 150 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 148 = true))
    (c2230 : (z 249 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 197 = true) ∨ ¬ (z 199 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2510 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 52 = true))
    (c2466 : (z 102 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 152 = true) ∨ ¬ (z 100 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2316 : (z 99 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 97 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c5 : (z 52 = true) ∨ (z 102 = true) ∨ (z 53 = true))
    (c2260 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 98 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c63 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 54 = true))
    (c2209 : (z 96 = true) ∨ (z 95 = true) ∨ (z 97 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c110 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 55 = true))
    (c2172 : (z 197 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 147 = true))
    (c2166 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 94 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c159 : (z 55 = true) ∨ (z 54 = true) ∨ (z 56 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2067 : (z 144 = true) ∨ (z 143 = true) ∨ (z 145 = true))
    (c2110 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c2059 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c215 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 57 = true))
    (c2079 : (z 144 = true) ∨ (z 196 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true))
    (c2019 : (z 194 = true) ∨ (z 142 = true) ∨ (z 144 = true) ∨ ¬ (z 92 = true))
    (c2016 : (z 93 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 91 = true))
    (c3000 : (z 57 = true) ∨ ¬ (z 101 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 103 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1970 : (z 91 = true) ∨ (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 143 = true))
    (c1960 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 92 = true))
    (c309 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1927 : (z 243 = true) ∨ (z 191 = true) ∨ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1909 : (z 90 = true) ∨ (z 89 = true) ∨ (z 91 = true))
    (c372 : (z 161 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 111 = true))
    (c365 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 60 = true))
    (c410 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c418 : (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 112 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1885 : (z 293 = true) ∨ (z 241 = true) ∨ (z 243 = true) ∨ ¬ (z 191 = true))
    (c1881 : (z 190 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 192 = true))
    (c1873 : (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 141 = true))
    (c1866 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 88 = true))
    (c428 : (z 111 = true) ∨ (z 161 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 163 = true))
    (c459 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c467 : (z 112 = true) ∨ (z 111 = true) ∨ (z 113 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1810 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 89 = true))
    (c525 : (z 164 = true) ∨ (z 163 = true) ∨ (z 165 = true))
    (c519 : (z 164 = true) ∨ (z 112 = true) ∨ (z 114 = true) ∨ ¬ (z 62 = true))
    (c515 : (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 63 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1759 : (z 87 = true) ∨ (z 86 = true) ∨ (z 88 = true))
    (c577 : (z 216 = true) ∨ (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 114 = true))
    (c574 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 113 = true))
    (c560 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1716 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 85 = true))
    (c1660 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 86 = true))
    (c1722 : (z 188 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c624 : (z 116 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 114 = true))
    (c630 : (z 217 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 165 = true) ∨ ¬ (z 167 = true))
    (c609 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1609 : (z 84 = true) ∨ (z 83 = true) ∨ (z 85 = true))
    (c1668 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c672 : (z 167 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 115 = true) ∨ ¬ (z 117 = true))
    (c665 : (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 66 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1629 : (z 135 = true) ∨ (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 185 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c725 : (z 168 = true) ∨ (z 167 = true) ∨ (z 169 = true))
    (c718 : (z 117 = true) ∨ ¬ (z 116 = true) ∨ ¬ (z 118 = true))
    (c710 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c759 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1566 : (z 84 = true) ∨ ¬ (z 83 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 82 = true))
    (c1569 : (z 185 = true) ∨ (z 133 = true) ∨ (z 135 = true) ∨ ¬ (z 83 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c778 : (z 118 = true) ∨ (z 168 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 170 = true))
    (c767 : (z 118 = true) ∨ (z 117 = true) ∨ (z 119 = true))
    (c819 : (z 170 = true) ∨ (z 118 = true) ∨ (z 120 = true) ∨ ¬ (z 68 = true))
    (c815 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 69 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1520 : (z 82 = true) ∨ (z 132 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 134 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c836 : (z 170 = true) ∨ (z 220 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 222 = true))
    (c826 : (z 170 = true) ∨ ¬ (z 169 = true) ∨ ¬ (z 171 = true))
    (c877 : (z 222 = true) ∨ (z 170 = true) ∨ (z 172 = true) ∨ ¬ (z 120 = true))
    (c871 : (z 69 = true) ∨ (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 119 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c891 : (z 273 = true) ∨ (z 272 = true) ∨ (z 274 = true))
    (c884 : (z 222 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c933 : (z 223 = true) ∨ (z 222 = true) ∨ (z 224 = true))
    (c927 : (z 223 = true) ∨ (z 171 = true) ∨ (z 173 = true) ∨ ¬ (z 121 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c1430 : (z 233 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c944 : (z 223 = true) ∨ (z 273 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 275 = true))
    (c985 : (z 275 = true) ∨ (z 223 = true) ∨ (z 225 = true) ∨ ¬ (z 173 = true))
    (c982 : (z 174 = true) ∨ ¬ (z 173 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 172 = true))
    (c1387 : (z 181 = true) ∨ (z 233 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 231 = true))
    (c992 : (z 275 = true) ∨ ¬ (z 274 = true) ∨ ¬ (z 276 = true))
    (c1043 : (z 309 = true) ∨ (z 275 = true) ∨ (z 277 = true) ∨ ¬ (z 225 = true))
    (c1038 : (z 276 = true) ∨ ¬ (z 174 = true) ∨ ¬ (z 224 = true) ∨ ¬ (z 226 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1283 : (z 230 = true) ∨ (z 229 = true) ∨ (z 231 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1243 : (z 307 = true) ∨ (z 279 = true) ∨ (z 281 = true) ∨ ¬ (z 229 = true))
    : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg1, neg2, neg3] using c3177
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit208 : (z 208 = true) := by
    simpa [neg3] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg3, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit308 : (z 308 = true) := by
    simpa [neg3] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg3, unit308] using c46
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg1, neg2, unit309] using c3173
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit300 : (z 300 = true) := by
    simpa [neg2, neg3] using c3147
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg1, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg2, unit252] using c2333
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg2, unit302, unit300] using c2295
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg3] using c3149
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg1] using c2476
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg1, neg2, neg3] using c3175
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg2, unit251] using c2284
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg2, unit252] using c2335
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg1] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg2] using c2233
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit149 : (z 149 = true) := by
    simpa [neg0, unit151] using c2367
  have unit152 : (z 152 = true) := by
    simpa [unit151, neg0] using c2417
  have unit148 : (z 148 = true) := by
    simpa [neg0, unit151, unit200, unit204, unit153, unit103] using c2846
  have unit147 : (z 147 = true) := by
    simpa [unit148, unit199, unit149] using c2273
  have unit102 : ¬ (z 102 = true) := by
    simpa [unit204, unit152, unit103] using c2522
  have unit101 : (z 101 = true) := by
    simpa [unit151, unit152, unit153] using c2470
  have unit198 : (z 198 = true) := by
    simpa [neg2, unit200, unit148] using c2277
  have unit98 : (z 98 = true) := by
    simpa [neg0, unit149, unit148] using c2321
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit249, unit147, unit199] using c2230
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit198, unit148] using c2223
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit102, unit101] using c2510
  have unit100 : ¬ (z 100 = true) := by
    simpa [unit102, unit101, unit152] using c2466
  have unit99 : ¬ (z 99 = true) := by
    simpa [unit100, unit101] using c2410
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit99, unit98, unit149] using c2316
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, unit198] using c2176
  have unit53 : (z 53 = true) := by
    simpa [unit52, unit102] using c5
  have unit96 : ¬ (z 96 = true) := by
    simpa [unit97, unit98] using c2260
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit54 : ¬ (z 54 = true) := by
    simpa [unit52, unit53, unit104] using c63
  have unit95 : (z 95 = true) := by
    simpa [unit96, unit97] using c2209
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit54, unit53] using c110
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit197, unit95, unit147] using c2172
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit96, unit95, unit146] using c2166
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit56 : (z 56 = true) := by
    simpa [unit55, unit54] using c159
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, unit146] using c2118
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit145] using c2067
  have unit93 : ¬ (z 93 = true) := by
    simpa [unit94, unit95] using c2110
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit94] using c2059
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit57 : ¬ (z 57 = true) := by
    simpa [unit55, unit56, unit107] using c215
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit144, unit196, unit195] using c2079
  have unit142 : (z 142 = true) := by
    simpa [unit194, unit144, unit92] using c2019
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit93, unit92, unit143] using c2016
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit57, unit101, unit106, unit103] using c3000
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit194, unit246, unit245] using c2037
  have unit193 : ¬ (z 193 = true) := by
    simpa [unit194, unit195] using c2026
  have unit192 : (z 192 = true) := by
    simpa [unit244, unit194, unit142] using c1977
  have unit141 : (z 141 = true) := by
    simpa [unit91, unit142, unit143] using c1970
  have unit90 : ¬ (z 90 = true) := by
    simpa [unit91, unit92] using c1960
  have unit59 : (z 59 = true) := by
    simpa [unit58, unit57] using c309
  have unit110 : (z 110 = true) := by
    simpa [unit58, unit109, unit108] using c321
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit244, unit245] using c1984
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit193, unit141] using c1927
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : (z 89 = true) := by
    simpa [unit90, unit91] using c1909
  have unit111 : ¬ (z 111 = true) := by
    simpa [unit161, unit59, unit109] using c372
  have unit60 : ¬ (z 60 = true) := by
    simpa [unit58, unit59, unit110] using c365
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit60, unit59] using c410
  have unit112 : ¬ (z 112 = true) := by
    simpa [unit111, unit110] using c418
  have unit242 : (z 242 = true) := by
    simpa [unit243, unit244] using c1933
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit241 : (z 241 = true) := by
    simpa [unit293, unit243, unit191] using c1885
  have unit190 : (z 190 = true) := by
    simpa [unit191, unit242, unit192] using c1881
  have unit139 : (z 139 = true) := by
    simpa [unit140, unit191, unit141] using c1873
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit90, unit89, unit140] using c1866
  have unit163 : ¬ (z 163 = true) := by
    simpa [unit111, unit161, unit162] using c428
  have unit62 : (z 62 = true) := by
    simpa [unit61, unit60] using c459
  have unit113 : (z 113 = true) := by
    simpa [unit112, unit111] using c467
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit291 : (z 291 = true) := by
    simpa [neg3, unit293, unit241] using c1843
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, unit242] using c1838
  have unit138 : (z 138 = true) := by
    simpa [unit139, unit190, unit140] using c1823
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit88, unit89] using c1810
  have unit165 : (z 165 = true) := by
    simpa [unit164, unit163] using c525
  have unit114 : (z 114 = true) := by
    simpa [unit164, unit112, unit62] using c519
  have unit63 : ¬ (z 63 = true) := by
    simpa [unit61, unit62, unit113] using c515
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit240, unit138, unit190] using c1780
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : (z 86 = true) := by
    simpa [unit87, unit88] using c1759
  have unit166 : (z 166 = true) := by
    simpa [unit216, unit164, unit114] using c577
  have unit115 : (z 115 = true) := by
    simpa [unit114, unit165, unit113] using c574
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit63, unit62] using c560
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit188, unit189] using c1726
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit87, unit86, unit137] using c1716
  have unit84 : ¬ (z 84 = true) := by
    simpa [unit85, unit86] using c1660
  have unit136 : ¬ (z 136 = true) := by
    simpa [unit188, unit86, unit138] using c1722
  have unit116 : (z 116 = true) := by
    simpa [unit115, unit166, unit114] using c624
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit217, unit115, unit165] using c630
  have unit65 : (z 65 = true) := by
    simpa [unit64, unit63] using c609
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit188] using c1675
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit83 : (z 83 = true) := by
    simpa [unit84, unit85] using c1609
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit136, unit137] using c1668
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit117 : ¬ (z 117 = true) := by
    simpa [unit167, unit65, unit115] using c672
  have unit66 : ¬ (z 66 = true) := by
    simpa [unit64, unit65, unit116] using c665
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit134 : (z 134 = true) := by
    simpa [unit135, unit136] using c1617
  have unit185 : ¬ (z 185 = true) := by
    simpa [unit135, unit187, unit186] using c1629
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit169 : (z 169 = true) := by
    simpa [unit168, unit167] using c725
  have unit118 : ¬ (z 118 = true) := by
    simpa [unit117, unit116] using c718
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit66, unit65] using c710
  have unit68 : (z 68 = true) := by
    simpa [unit67, unit66] using c759
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit236, unit134, unit186] using c1580
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit84, unit83, unit134] using c1566
  have unit133 : (z 133 = true) := by
    simpa [unit185, unit135, unit83] using c1569
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit170 : ¬ (z 170 = true) := by
    simpa [unit118, unit168, unit169] using c778
  have unit119 : (z 119 = true) := by
    simpa [unit118, unit117] using c767
  have unit120 : (z 120 = true) := by
    simpa [unit170, unit118, unit68] using c819
  have unit69 : ¬ (z 69 = true) := by
    simpa [unit67, unit68, unit119] using c815
  have unit183 : (z 183 = true) := by
    simpa [unit184, unit185] using c1525
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit132 : (z 132 = true) := by
    simpa [unit82, unit133, unit134] using c1520
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit222 : ¬ (z 222 = true) := by
    simpa [unit170, unit220, unit221] using c836
  have unit171 : ¬ (z 171 = true) := by
    simpa [unit170, unit169] using c826
  have unit172 : (z 172 = true) := by
    simpa [unit222, unit170, unit120] using c877
  have unit121 : (z 121 = true) := by
    simpa [unit69, unit120, unit119] using c871
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit131 : (z 131 = true) := by
    simpa [unit132, unit183, unit133] using c1473
  have unit274 : (z 274 = true) := by
    simpa [unit273, unit272] using c891
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit222, unit221] using c884
  have unit224 : (z 224 = true) := by
    simpa [unit223, unit222] using c933
  have unit173 : (z 173 = true) := by
    simpa [unit223, unit171, unit121] using c927
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit282 : (z 282 = true) := by
    simpa [neg3, unit284, unit232] using c1393
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit233, unit131, unit183] using c1430
  have unit275 : ¬ (z 275 = true) := by
    simpa [unit223, unit273, unit274] using c944
  have unit225 : (z 225 = true) := by
    simpa [unit275, unit223, unit173] using c985
  have unit174 : (z 174 = true) := by
    simpa [unit173, unit224, unit172] using c982
  have unit231 : ¬ (z 231 = true) := by
    simpa [unit181, unit233, unit232] using c1387
  have unit276 : ¬ (z 276 = true) := by
    simpa [unit275, unit274] using c992
  have unit277 : (z 277 = true) := by
    simpa [unit309, unit275, unit225] using c1043
  have unit226 : ¬ (z 226 = true) := by
    simpa [unit276, unit174, unit224] using c1038
  have unit230 : ¬ (z 230 = true) := by
    simpa [unit231, unit232] using c1334
  have unit281 : ¬ (z 281 = true) := by
    simpa [unit231, unit283, unit282] using c1345
  have unit278 : ¬ (z 278 = true) := by
    simpa [unit226, unit276, unit277] using c1094
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit231] using c1283
  have unit279 : ¬ (z 279 = true) := by
    simpa [unit278, unit277] using c1142
  simpa [neg3, unit279, unit281, unit229] using c1243

theorem derive51_3179 (z : ℕ → Bool)
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c2476 : (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 204 = true))
    (c84 : (z 155 = true) ∨ (z 205 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 207 = true))
    (c2525 : (z 204 = true) ∨ (z 203 = true) ∨ (z 154 = true))
    (c24 : (z 103 = true) ∨ (z 204 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 155 = true))
    (c2735 : (z 153 = true) ∨ ¬ (z 103 = true) ∨ (z 151 = true))
    (c2418 : (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 152 = true))
    (c2520 : (z 102 = true) ∨ (z 152 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 103 = true))
    (c196 : (z 307 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 260 = true))
    (c242 : (z 260 = true) ∨ ¬ (z 259 = true) ∨ ¬ (z 261 = true))
    (c291 : (z 261 = true) ∨ (z 260 = true) ∨ (z 262 = true))
    (c2745 : ¬ (z 208 = true) ∨ (z 209 = true) ∨ ¬ (z 259 = true))
    (c80 : (z 156 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 206 = true) ∨ ¬ (z 154 = true))
    (c132 : (z 157 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 155 = true))
    (c182 : (z 158 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 156 = true))
    (c232 : (z 159 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 157 = true))
    (c288 : (z 261 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 209 = true) ∨ ¬ (z 211 = true))
    (c2757 : ¬ (z 262 = true) ∨ (z 261 = true) ∨ (z 211 = true) ∨ (z 265 = true))
    (c344 : (z 211 = true) ∨ (z 261 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 263 = true))
    (c392 : (z 263 = true) ∨ ¬ (z 262 = true) ∨ ¬ (z 264 = true))
    (c238 : (z 260 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 208 = true) ∨ ¬ (z 210 = true))
    (c333 : (z 211 = true) ∨ (z 210 = true) ∨ (z 212 = true))
    (c20 : (z 104 = true) ∨ ¬ (z 103 = true) ∨ ¬ (z 154 = true) ∨ ¬ (z 153 = true))
    (c72 : (z 105 = true) ∨ ¬ (z 104 = true) ∨ ¬ (z 155 = true) ∨ ¬ (z 103 = true))
    (c124 : (z 106 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 156 = true) ∨ ¬ (z 104 = true))
    (c174 : (z 107 = true) ∨ ¬ (z 106 = true) ∨ ¬ (z 157 = true) ∨ ¬ (z 105 = true))
    (c224 : (z 108 = true) ∨ ¬ (z 107 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 106 = true))
    (c280 : (z 210 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 158 = true) ∨ ¬ (z 160 = true))
    (c2859 : (z 160 = true) ∨ (z 162 = true) ∨ ¬ (z 159 = true))
    (c438 : (z 264 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 214 = true))
    (c494 : (z 214 = true) ∨ (z 264 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 266 = true))
    (c542 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ ¬ (z 267 = true))
    (c2867 : (z 266 = true) ∨ ¬ (z 265 = true) ∨ (z 268 = true))
    (c3096 : (z 260 = true) ∨ ¬ (z 209 = true) ∨ (z 261 = true) ∨ ¬ (z 259 = true) ∨ (z 211 = true) ∨ (z 214 = true) ∨ ¬ (z 216 = true))
    (c326 : (z 160 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 161 = true))
    (c386 : (z 161 = true) ∨ (z 211 = true) ∨ ¬ (z 212 = true) ∨ ¬ (z 213 = true))
    (c483 : (z 214 = true) ∨ (z 213 = true) ∨ (z 215 = true))
    (c584 : (z 216 = true) ∨ ¬ (z 215 = true) ∨ ¬ (z 217 = true))
    (c644 : (z 217 = true) ∨ (z 267 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 269 = true))
    (c692 : (z 269 = true) ∨ ¬ (z 268 = true) ∨ ¬ (z 270 = true))
    (c741 : (z 270 = true) ∨ (z 269 = true) ∨ (z 271 = true))
    (c535 : (z 266 = true) ∨ (z 214 = true) ∨ (z 216 = true) ∨ ¬ (z 164 = true))
    (c274 : (z 109 = true) ∨ ¬ (z 108 = true) ∨ ¬ (z 159 = true) ∨ ¬ (z 107 = true))
    (c2890 : ¬ (z 259 = true) ∨ (z 218 = true))
    (c2279 : (z 148 = true) ∨ (z 200 = true) ∨ ¬ (z 199 = true) ∨ ¬ (z 198 = true))
    (c2176 : (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 198 = true))
    (c2228 : (z 147 = true) ∨ (z 197 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 199 = true))
    (c2797 : ¬ (z 198 = true) ∨ (z 197 = true) ∨ ¬ (z 100 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true) ∨ (z 151 = true))
    (c2322 : (z 200 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 148 = true) ∨ ¬ (z 150 = true))
    (c2125 : (z 196 = true) ∨ (z 195 = true) ∨ (z 197 = true))
    (c2223 : (z 146 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 198 = true) ∨ ¬ (z 148 = true))
    (c2410 : (z 100 = true) ∨ ¬ (z 99 = true) ∨ ¬ (z 101 = true))
    (c2310 : (z 98 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 99 = true))
    (c2844 : ¬ (z 150 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 149 = true) ∨ (z 151 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 148 = true) ∨ (z 144 = true) ∨ (z 200 = true))
    (c2515 : (z 101 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 153 = true) ∨ ¬ (z 52 = true))
    (c2259 : (z 97 = true) ∨ (z 96 = true) ∨ (z 98 = true))
    (c2077 : (z 246 = true) ∨ (z 194 = true) ∨ (z 196 = true) ∨ ¬ (z 144 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c2122 : (z 196 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c6 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 53 = true))
    (c2791 : (z 52 = true) ∨ ¬ (z 102 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 108 = true))
    (c57 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c2216 : (z 97 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 95 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2842 : ¬ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 296 = true) ∨ (z 295 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2109 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c2066 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 92 = true))
    (c115 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 105 = true) ∨ ¬ (z 55 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1981 : (z 192 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 244 = true) ∨ ¬ (z 194 = true))
    (c2023 : (z 142 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 144 = true))
    (c2010 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c160 : (z 55 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 56 = true))
    (c209 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c1883 : (z 242 = true) ∨ (z 241 = true) ∨ (z 243 = true))
    (c2927 : ¬ (z 190 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 193 = true) ∨ (z 243 = true) ∨ (z 242 = true) ∨ (z 197 = true) ∨ (z 250 = true) ∨ (z 200 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1973 : (z 141 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 143 = true))
    (c1959 : (z 91 = true) ∨ (z 90 = true) ∨ (z 92 = true))
    (c316 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 57 = true))
    (c1843 : (z 307 = true) ∨ (z 291 = true) ∨ (z 293 = true) ∨ ¬ (z 241 = true))
    (c1837 : (z 190 = true) ∨ (z 242 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 240 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1930 : (z 243 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 193 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c1916 : (z 91 = true) ∨ ¬ (z 90 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 89 = true))
    (c359 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c321 : (z 58 = true) ∨ (z 110 = true) ∨ ¬ (z 109 = true) ∨ ¬ (z 108 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1860 : (z 89 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 90 = true))
    (c1809 : (z 88 = true) ∨ (z 87 = true) ∨ (z 89 = true))
    (c1870 : (z 89 = true) ∨ (z 139 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 141 = true))
    (c371 : (z 59 = true) ∨ (z 111 = true) ∨ ¬ (z 110 = true) ∨ ¬ (z 109 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1820 : (z 88 = true) ∨ (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 140 = true))
    (c424 : (z 112 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 162 = true) ∨ ¬ (z 110 = true))
    (c427 : (z 213 = true) ∨ (z 161 = true) ∨ (z 163 = true) ∨ ¬ (z 111 = true))
    (c415 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 111 = true) ∨ ¬ (z 61 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1777 : (z 240 = true) ∨ (z 188 = true) ∨ (z 190 = true) ∨ ¬ (z 138 = true))
    (c1773 : (z 137 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 139 = true))
    (c1766 : (z 88 = true) ∨ ¬ (z 87 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 86 = true))
    (c471 : (z 61 = true) ∨ (z 113 = true) ∨ ¬ (z 112 = true) ∨ ¬ (z 111 = true))
    (c526 : (z 164 = true) ∨ ¬ (z 163 = true) ∨ ¬ (z 165 = true))
    (c2750 : (z 164 = true) ∨ (z 166 = true) ∨ ¬ (z 163 = true))
    (c460 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c1730 : (z 239 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1723 : (z 136 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 138 = true))
    (c1710 : (z 86 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 87 = true))
    (c509 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c521 : (z 62 = true) ∨ (z 114 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 112 = true))
    (c1676 : (z 187 = true) ∨ ¬ (z 186 = true) ∨ ¬ (z 188 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1659 : (z 85 = true) ∨ (z 84 = true) ∨ (z 86 = true))
    (c1670 : (z 85 = true) ∨ (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 137 = true))
    (c572 : (z 165 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 113 = true) ∨ ¬ (z 115 = true))
    (c565 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 64 = true))
    (c610 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c1625 : (z 186 = true) ∨ (z 185 = true) ∨ (z 187 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    (c1622 : (z 186 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 136 = true))
    (c1616 : (z 85 = true) ∨ ¬ (z 84 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 83 = true))
    (c628 : (z 115 = true) ∨ (z 165 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 167 = true))
    (c618 : (z 115 = true) ∨ ¬ (z 114 = true) ∨ ¬ (z 116 = true))
    (c667 : (z 116 = true) ∨ (z 115 = true) ∨ (z 117 = true))
    (c659 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c1585 : (z 287 = true) ∨ (z 235 = true) ∨ (z 237 = true) ∨ ¬ (z 185 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1579 : (z 134 = true) ∨ (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 184 = true))
    (c1568 : (z 134 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 135 = true))
    (c1560 : (z 83 = true) ∨ ¬ (z 82 = true) ∨ ¬ (z 84 = true))
    (c686 : (z 167 = true) ∨ (z 217 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 219 = true))
    (c676 : (z 167 = true) ∨ ¬ (z 166 = true) ∨ ¬ (z 168 = true))
    (c727 : (z 219 = true) ∨ (z 167 = true) ∨ (z 169 = true) ∨ ¬ (z 117 = true))
    (c715 : (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 117 = true) ∨ ¬ (z 67 = true))
    (c719 : (z 168 = true) ∨ (z 116 = true) ∨ (z 118 = true) ∨ ¬ (z 66 = true))
    (c760 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c1526 : (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 185 = true))
    (c1475 : (z 183 = true) ∨ (z 182 = true) ∨ (z 184 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1509 : (z 82 = true) ∨ (z 81 = true) ∨ (z 83 = true))
    (c734 : (z 219 = true) ∨ ¬ (z 218 = true) ∨ ¬ (z 220 = true))
    (c783 : (z 220 = true) ∨ (z 219 = true) ∨ (z 221 = true))
    (c771 : (z 67 = true) ∨ (z 119 = true) ∨ ¬ (z 118 = true) ∨ ¬ (z 117 = true))
    (c777 : (z 220 = true) ∨ (z 168 = true) ∨ (z 170 = true) ∨ ¬ (z 118 = true))
    (c809 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1484 : (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 235 = true))
    (c1433 : (z 233 = true) ∨ (z 232 = true) ∨ (z 234 = true))
    (c1469 : (z 183 = true) ∨ (z 131 = true) ∨ (z 133 = true) ∨ ¬ (z 81 = true))
    (c794 : (z 220 = true) ∨ (z 270 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 272 = true))
    (c824 : (z 120 = true) ∨ ¬ (z 119 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 118 = true))
    (c832 : (z 171 = true) ∨ ¬ (z 170 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 169 = true))
    (c835 : (z 272 = true) ∨ (z 220 = true) ∨ (z 222 = true) ∨ ¬ (z 170 = true))
    (c865 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 70 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1427 : (z 233 = true) ∨ (z 181 = true) ∨ (z 183 = true) ∨ ¬ (z 131 = true))
    (c1393 : (z 307 = true) ∨ (z 282 = true) ∨ (z 284 = true) ∨ ¬ (z 232 = true))
    (c842 : (z 272 = true) ∨ ¬ (z 271 = true) ∨ ¬ (z 273 = true))
    (c874 : (z 121 = true) ∨ ¬ (z 120 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 119 = true))
    (c888 : (z 273 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 221 = true) ∨ ¬ (z 223 = true))
    (c882 : (z 172 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 170 = true))
    (c934 : (z 223 = true) ∨ ¬ (z 222 = true) ∨ ¬ (z 224 = true))
    (c921 : (z 70 = true) ∨ (z 122 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 120 = true))
    (c910 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c1385 : (z 283 = true) ∨ (z 231 = true) ∨ (z 233 = true) ∨ ¬ (z 181 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c930 : (z 223 = true) ∨ ¬ (z 121 = true) ∨ ¬ (z 171 = true) ∨ ¬ (z 173 = true))
    (c980 : (z 224 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 172 = true) ∨ ¬ (z 174 = true))
    (c959 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c1343 : (z 309 = true) ∨ (z 281 = true) ∨ (z 283 = true) ∨ ¬ (z 231 = true))
    (c1339 : (z 230 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 232 = true))
    (c1331 : (z 179 = true) ∨ ¬ (z 180 = true) ∨ ¬ (z 231 = true) ∨ ¬ (z 181 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    (c1025 : (z 174 = true) ∨ (z 173 = true) ∨ (z 175 = true))
    (c1022 : (z 174 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 122 = true) ∨ ¬ (z 124 = true))
    (c1289 : (z 229 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 281 = true) ∨ ¬ (z 231 = true))
    (c1231 : (z 177 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 179 = true))
    (c1078 : (z 124 = true) ∨ (z 174 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 176 = true))
    (c1126 : (z 176 = true) ∨ ¬ (z 175 = true) ∨ ¬ (z 177 = true))
    : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit150 : (z 150 = true) := by
    simpa [neg2, neg3, neg4] using c3178
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg2, neg3, neg4] using c3177
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg2, neg3, neg4] using c3175
  have unit99 : (z 99 = true) := by
    simpa [unit151, unit150, neg1] using c2371
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg2, neg3, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg3] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg3, unit252] using c2335
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg2] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit204 : ¬ (z 204 = true) := by
    simpa [unit203, neg2] using c2476
  have unit155 : (z 155 = true) := by
    simpa [unit205, unit206, unit207] using c84
  have unit154 : (z 154 = true) := by
    simpa [unit204, unit203] using c2525
  have unit103 : (z 103 = true) := by
    simpa [unit204, unit154, unit155] using c24
  have unit153 : (z 153 = true) := by
    simpa [unit103, unit151] using c2735
  have unit152 : ¬ (z 152 = true) := by
    simpa [unit151, unit150] using c2418
  have unit102 : (z 102 = true) := by
    simpa [unit152, unit153, unit103] using c2520
  have unit260 : ¬ (z 260 = true) := by
    simpa [neg4, unit208, unit258] using c196
  have unit261 : ¬ (z 261 = true) := by
    simpa [unit260, unit259] using c242
  have unit262 : (z 262 = true) := by
    simpa [unit261, unit260] using c291
  have unit209 : (z 209 = true) := by
    simpa [unit208, unit259] using c2745
  have unit156 : (z 156 = true) := by
    simpa [unit155, unit206, unit154] using c80
  have unit157 : (z 157 = true) := by
    simpa [unit156, unit207, unit155] using c132
  have unit158 : (z 158 = true) := by
    simpa [unit157, unit208, unit156] using c182
  have unit159 : (z 159 = true) := by
    simpa [unit158, unit209, unit157] using c232
  have unit211 : ¬ (z 211 = true) := by
    simpa [unit261, unit159, unit209] using c288
  have unit265 : (z 265 = true) := by
    simpa [unit262, unit261, unit211] using c2757
  have unit263 : ¬ (z 263 = true) := by
    simpa [unit211, unit261, unit262] using c344
  have unit264 : ¬ (z 264 = true) := by
    simpa [unit263, unit262] using c392
  have unit210 : ¬ (z 210 = true) := by
    simpa [unit260, unit158, unit208] using c238
  have unit212 : (z 212 = true) := by
    simpa [unit211, unit210] using c333
  have unit104 : (z 104 = true) := by
    simpa [unit103, unit154, unit153] using c20
  have unit105 : (z 105 = true) := by
    simpa [unit104, unit155, unit103] using c72
  have unit106 : (z 106 = true) := by
    simpa [unit105, unit156, unit104] using c124
  have unit107 : (z 107 = true) := by
    simpa [unit106, unit157, unit105] using c174
  have unit108 : (z 108 = true) := by
    simpa [unit107, unit158, unit106] using c224
  have unit160 : ¬ (z 160 = true) := by
    simpa [unit210, unit108, unit158] using c280
  have unit162 : (z 162 = true) := by
    simpa [unit160, unit159] using c2859
  have unit214 : ¬ (z 214 = true) := by
    simpa [unit264, unit162, unit212] using c438
  have unit266 : ¬ (z 266 = true) := by
    simpa [unit214, unit264, unit265] using c494
  have unit267 : ¬ (z 267 = true) := by
    simpa [unit266, unit265] using c542
  have unit268 : (z 268 = true) := by
    simpa [unit266, unit265] using c2867
  have unit216 : ¬ (z 216 = true) := by
    simpa [unit260, unit209, unit261, unit259, unit211, unit214] using c3096
  have unit161 : ¬ (z 161 = true) := by
    simpa [unit160, unit159] using c326
  have unit213 : ¬ (z 213 = true) := by
    simpa [unit161, unit211, unit212] using c386
  have unit215 : (z 215 = true) := by
    simpa [unit214, unit213] using c483
  have unit217 : ¬ (z 217 = true) := by
    simpa [unit216, unit215] using c584
  have unit269 : ¬ (z 269 = true) := by
    simpa [unit217, unit267, unit268] using c644
  have unit270 : ¬ (z 270 = true) := by
    simpa [unit269, unit268] using c692
  have unit271 : (z 271 = true) := by
    simpa [unit270, unit269] using c741
  have unit164 : ¬ (z 164 = true) := by
    simpa [unit266, unit214, unit216] using c535
  have unit109 : (z 109 = true) := by
    simpa [unit108, unit159, unit107] using c274
  have unit218 : (z 218 = true) := by
    simpa [unit259] using c2890
  have unit148 : (z 148 = true) := by
    simpa [unit200, unit199, neg0] using c2279
  have unit196 : ¬ (z 196 = true) := by
    simpa [unit197, neg0] using c2176
  have unit147 : (z 147 = true) := by
    simpa [unit197, neg0, unit199] using c2228
  have unit100 : ¬ (z 100 = true) := by
    simpa [neg0, unit197, unit150, unit199, unit200, unit151] using c2797
  have unit98 : ¬ (z 98 = true) := by
    simpa [unit200, unit148, unit150] using c2322
  have unit195 : (z 195 = true) := by
    simpa [unit196, unit197] using c2125
  have unit146 : (z 146 = true) := by
    simpa [unit147, neg0, unit148] using c2223
  have unit101 : ¬ (z 101 = true) := by
    simpa [unit100, unit99] using c2410
  have unit97 : ¬ (z 97 = true) := by
    simpa [unit98, unit99] using c2310
  have unit144 : (z 144 = true) := by
    simpa [unit150, unit146, neg1, unit151, unit147, unit148, unit200] using c2844
  have unit52 : ¬ (z 52 = true) := by
    simpa [unit101, unit102, unit153] using c2515
  have unit96 : (z 96 = true) := by
    simpa [unit97, unit98] using c2259
  have unit194 : (z 194 = true) := by
    simpa [unit246, unit196, unit144] using c2077
  have unit145 : (z 145 = true) := by
    simpa [unit144, unit146] using c2118
  have unit94 : ¬ (z 94 = true) := by
    simpa [unit196, unit144, unit146] using c2122
  have unit53 : ¬ (z 53 = true) := by
    simpa [unit52, unit102] using c6
  have unit59 : ¬ (z 59 = true) := by
    simpa [unit52, unit102, unit105, unit108] using c2791
  have unit54 : (z 54 = true) := by
    simpa [unit53, unit52] using c57
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit97, unit96, unit147] using c2216
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit245, unit195] using c2031
  have unit244 : (z 244 = true) := by
    simpa [unit296, unit246, unit194] using c2035
  have unit242 : ¬ (z 242 = true) := by
    simpa [unit194, unit195, unit245, unit246, unit296, unit295] using c2842
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit95] using c2109
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit94, unit93, unit144] using c2066
  have unit55 : ¬ (z 55 = true) := by
    simpa [unit53, unit54, unit105] using c115
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit295, unit193, unit245] using c1988
  have unit192 : (z 192 = true) := by
    simpa [unit193, unit244, unit194] using c1981
  have unit142 : (z 142 = true) := by
    simpa [unit143, unit194, unit144] using c2023
  have unit91 : ¬ (z 91 = true) := by
    simpa [unit92, unit93] using c2010
  have unit56 : ¬ (z 56 = true) := by
    simpa [unit55, unit54] using c160
  have unit57 : (z 57 = true) := by
    simpa [unit56, unit55] using c209
  have unit241 : (z 241 = true) := by
    simpa [unit242, unit243] using c1883
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit195, unit194, unit193, unit243, unit242, unit197, neg3, unit200] using c2927
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit141 : (z 141 = true) := by
    simpa [unit142, unit193, unit143] using c1973
  have unit90 : (z 90 = true) := by
    simpa [unit91, unit92] using c1959
  have unit58 : ¬ (z 58 = true) := by
    simpa [unit59, unit109, unit57] using c316
  have unit291 : (z 291 = true) := by
    simpa [neg4, unit293, unit241] using c1843
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit190, unit242, unit241] using c1837
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit243, unit141, unit193] using c1930
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit89 : ¬ (z 89 = true) := by
    simpa [unit91, unit90, unit141] using c1916
  have unit60 : (z 60 = true) := by
    simpa [unit59, unit58] using c359
  have unit110 : (z 110 = true) := by
    simpa [unit58, unit109, unit108] using c321
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit88 : ¬ (z 88 = true) := by
    simpa [unit89, unit90] using c1860
  have unit87 : (z 87 = true) := by
    simpa [unit88, unit89] using c1809
  have unit139 : (z 139 = true) := by
    simpa [unit89, unit140, unit141] using c1870
  have unit111 : (z 111 = true) := by
    simpa [unit59, unit110, unit109] using c371
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  have unit138 : (z 138 = true) := by
    simpa [unit88, unit139, unit140] using c1820
  have unit112 : (z 112 = true) := by
    simpa [unit111, unit162, unit110] using c424
  have unit163 : (z 163 = true) := by
    simpa [unit213, unit161, unit111] using c427
  have unit61 : ¬ (z 61 = true) := by
    simpa [unit59, unit60, unit111] using c415
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit188 : (z 188 = true) := by
    simpa [unit240, unit190, unit138] using c1777
  have unit137 : (z 137 = true) := by
    simpa [unit138, unit189, unit139] using c1773
  have unit86 : ¬ (z 86 = true) := by
    simpa [unit88, unit87, unit138] using c1766
  have unit113 : (z 113 = true) := by
    simpa [unit61, unit112, unit111] using c471
  have unit165 : ¬ (z 165 = true) := by
    simpa [unit164, unit163] using c526
  have unit166 : (z 166 = true) := by
    simpa [unit164, unit163] using c2750
  have unit62 : ¬ (z 62 = true) := by
    simpa [unit61, unit60] using c460
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit239, unit137, unit189] using c1730
  have unit136 : (z 136 = true) := by
    simpa [unit137, unit188, unit138] using c1723
  have unit85 : ¬ (z 85 = true) := by
    simpa [unit86, unit87] using c1710
  have unit63 : (z 63 = true) := by
    simpa [unit62, unit61] using c509
  have unit114 : (z 114 = true) := by
    simpa [unit62, unit113, unit112] using c521
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit187, unit188] using c1676
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit84 : (z 84 = true) := by
    simpa [unit85, unit86] using c1659
  have unit135 : (z 135 = true) := by
    simpa [unit85, unit136, unit137] using c1670
  have unit115 : ¬ (z 115 = true) := by
    simpa [unit165, unit63, unit113] using c572
  have unit64 : ¬ (z 64 = true) := by
    simpa [unit62, unit63, unit114] using c565
  have unit65 : ¬ (z 65 = true) := by
    simpa [unit64, unit63] using c610
  have unit185 : (z 185 = true) := by
    simpa [unit186, unit187] using c1625
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit287 : ¬ (z 287 = true) := by
    simpa [unit237, unit289, unit288] using c1645
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit186, unit84, unit136] using c1622
  have unit83 : ¬ (z 83 = true) := by
    simpa [unit85, unit84, unit135] using c1616
  have unit167 : ¬ (z 167 = true) := by
    simpa [unit115, unit165, unit166] using c628
  have unit116 : ¬ (z 116 = true) := by
    simpa [unit115, unit114] using c618
  have unit117 : (z 117 = true) := by
    simpa [unit116, unit115] using c667
  have unit66 : (z 66 = true) := by
    simpa [unit65, unit64] using c659
  have unit235 : (z 235 = true) := by
    simpa [unit287, unit237, unit185] using c1585
  have unit286 : ¬ (z 286 = true) := by
    simpa [unit287, unit288] using c1592
  have unit285 : (z 285 = true) := by
    simpa [unit286, unit287] using c1541
  have unit184 : ¬ (z 184 = true) := by
    simpa [unit134, unit186, unit185] using c1579
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit134, unit135] using c1568
  have unit82 : ¬ (z 82 = true) := by
    simpa [unit83, unit84] using c1560
  have unit219 : ¬ (z 219 = true) := by
    simpa [unit167, unit217, unit218] using c686
  have unit168 : ¬ (z 168 = true) := by
    simpa [unit167, unit166] using c676
  have unit169 : (z 169 = true) := by
    simpa [unit219, unit167, unit117] using c727
  have unit67 : ¬ (z 67 = true) := by
    simpa [unit65, unit66, unit117] using c715
  have unit118 : (z 118 = true) := by
    simpa [unit168, unit116, unit66] using c719
  have unit68 : ¬ (z 68 = true) := by
    simpa [unit67, unit66] using c760
  have unit183 : ¬ (z 183 = true) := by
    simpa [unit184, unit185] using c1526
  have unit182 : (z 182 = true) := by
    simpa [unit183, unit184] using c1475
  have unit234 : ¬ (z 234 = true) := by
    simpa [unit184, unit236, unit235] using c1537
  have unit81 : (z 81 = true) := by
    simpa [unit82, unit83] using c1509
  have unit220 : ¬ (z 220 = true) := by
    simpa [unit219, unit218] using c734
  have unit221 : (z 221 = true) := by
    simpa [unit220, unit219] using c783
  have unit119 : (z 119 = true) := by
    simpa [unit67, unit118, unit117] using c771
  have unit170 : (z 170 = true) := by
    simpa [unit220, unit168, unit118] using c777
  have unit69 : (z 69 = true) := by
    simpa [unit68, unit67] using c809
  have unit284 : ¬ (z 284 = true) := by
    simpa [unit234, unit286, unit285] using c1495
  have unit233 : ¬ (z 233 = true) := by
    simpa [unit234, unit235] using c1484
  have unit232 : (z 232 = true) := by
    simpa [unit233, unit234] using c1433
  have unit131 : (z 131 = true) := by
    simpa [unit183, unit133, unit81] using c1469
  have unit272 : ¬ (z 272 = true) := by
    simpa [unit220, unit270, unit271] using c794
  have unit120 : (z 120 = true) := by
    simpa [unit119, unit170, unit118] using c824
  have unit171 : (z 171 = true) := by
    simpa [unit170, unit221, unit169] using c832
  have unit222 : (z 222 = true) := by
    simpa [unit272, unit220, unit170] using c835
  have unit70 : ¬ (z 70 = true) := by
    simpa [unit68, unit69, unit120] using c865
  have unit283 : ¬ (z 283 = true) := by
    simpa [unit284, unit285] using c1442
  have unit181 : (z 181 = true) := by
    simpa [unit233, unit183, unit131] using c1427
  have unit282 : (z 282 = true) := by
    simpa [neg4, unit284, unit232] using c1393
  have unit273 : ¬ (z 273 = true) := by
    simpa [unit272, unit271] using c842
  have unit121 : (z 121 = true) := by
    simpa [unit120, unit171, unit119] using c874
  have unit223 : ¬ (z 223 = true) := by
    simpa [unit273, unit171, unit221] using c888
  have unit172 : (z 172 = true) := by
    simpa [unit171, unit222, unit170] using c882
  have unit224 : ¬ (z 224 = true) := by
    simpa [unit223, unit222] using c934
  have unit122 : (z 122 = true) := by
    simpa [unit70, unit121, unit120] using c921
  have unit71 : ¬ (z 71 = true) := by
    simpa [unit70, unit69] using c910
  have unit231 : (z 231 = true) := by
    simpa [unit283, unit233, unit181] using c1385
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit232, unit182] using c1381
  have unit173 : ¬ (z 173 = true) := by
    simpa [unit223, unit121, unit171] using c930
  have unit174 : ¬ (z 174 = true) := by
    simpa [unit224, unit122, unit172] using c980
  have unit72 : (z 72 = true) := by
    simpa [unit71, unit70] using c959
  have unit281 : (z 281 = true) := by
    simpa [unit309, unit283, unit231] using c1343
  have unit230 : (z 230 = true) := by
    simpa [unit231, unit282, unit232] using c1339
  have unit179 : (z 179 = true) := by
    simpa [unit180, unit231, unit181] using c1331
  have unit178 : (z 178 = true) := by
    simpa [unit179, unit230, unit180] using c1281
  have unit175 : (z 175 = true) := by
    simpa [unit174, unit173] using c1025
  have unit124 : ¬ (z 124 = true) := by
    simpa [unit174, unit72, unit122] using c1022
  have unit229 : (z 229 = true) := by
    simpa [unit230, unit281, unit231] using c1289
  have unit177 : (z 177 = true) := by
    simpa [unit178, unit229, unit179] using c1231
  have unit176 : ¬ (z 176 = true) := by
    simpa [unit124, unit174, unit175] using c1078
  simpa [unit176, unit175, unit177] using c1126

theorem derive51_3180 (z : ℕ → Bool)
    (c2793 : (z 195 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 242 = true))
    (c2897 : ¬ (z 243 = true) ∨ (z 242 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 245 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c1933 : (z 243 = true) ∨ (z 242 = true) ∨ (z 244 = true))
    (c2123 : (z 144 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 146 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2080 : (z 246 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit195 : (z 195 = true) := by
    simpa [neg2, neg4, neg5, neg6, neg0] using c2793
  have unit243 : ¬ (z 243 = true) := by
    simpa [neg0, neg3, neg5] using c2897
  have unit145 : (z 145 = true) := by
    simpa [neg7, neg2, unit195] using c2129
  have unit244 : (z 244 = true) := by
    simpa [unit243, neg0] using c1933
  have unit144 : (z 144 = true) := by
    simpa [unit145, neg2, neg1] using c2123
  have unit194 : (z 194 = true) := by
    simpa [neg6, neg5, unit244] using c2037
  simpa [neg6, unit144, unit194, neg2] using c2080

theorem derive51_3181 (z : ℕ → Bool)
    (c1818 : (z 139 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1822 : (z 190 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 140 = true))
    (c1871 : (z 89 = true) ∨ (z 141 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 139 = true))
    (c1910 : (z 90 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 91 = true))
    (c1865 : (z 88 = true) ∨ ¬ (z 89 = true) ∨ ¬ (z 140 = true) ∨ ¬ (z 90 = true))
    : ¬ (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 140 = true) ∨ (z 141 = true) ∨ ¬ (z 91 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit139 : (z 139 = true) := by
    simpa [neg0, neg2] using c1818
  have unit88 : ¬ (z 88 = true) := by
    simpa [neg1, neg0, neg2] using c1822
  have unit89 : (z 89 = true) := by
    simpa [neg3, neg2, unit139] using c1871
  have unit90 : (z 90 = true) := by
    simpa [unit89, neg4] using c1910
  simpa [unit88, unit89, neg2, unit90] using c1865

theorem derive51_3192 (z : ℕ → Bool)
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1788 : (z 291 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1943 : (z 309 = true) ∨ (z 293 = true) ∨ (z 295 = true) ∨ ¬ (z 243 = true))
    (c1846 : (z 307 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 293 = true))
    : ¬ (z 239 = true) ∨ ¬ (z 238 = true) ∨ (z 190 = true) ∨ (z 188 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit189 : (z 189 = true) := by
    simpa [neg3, neg2] using c1775
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg2, unit189] using c1826
  have unit308 : (z 308 = true) := by
    simpa [neg6] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg6, unit308] using c46
  have unit240 : (z 240 = true) := by
    simpa [neg3, neg0, neg1] using c1737
  have unit241 : (z 241 = true) := by
    simpa [unit240, neg4] using c1834
  have unit243 : (z 243 = true) := by
    simpa [unit191, neg4, unit241] using c1887
  have unit291 : (z 291 = true) := by
    simpa [unit189, neg0, unit241] using c1788
  have unit293 : (z 293 = true) := by
    simpa [unit309, neg5, unit243] using c1943
  simpa [neg6, unit241, unit291, unit293] using c1846

theorem derive51_3193 (z : ℕ → Bool)
    (c3192 : ¬ (z 239 = true) ∨ ¬ (z 238 = true) ∨ (z 190 = true) ∨ (z 188 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true) ∨ (z 307 = true))
    (c1734 : (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 240 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    : ¬ (z 238 = true) ∨ (z 190 = true) ∨ (z 307 = true) ∨ (z 188 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg0, neg1, neg3, neg4, neg5, neg2] using c3192
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit239, neg0] using c1734
  have unit241 : (z 241 = true) := by
    simpa [unit239, neg4] using c2762
  simpa [neg1, unit240, unit241, neg4] using c1836

theorem derive51_3194 (z : ℕ → Bool)
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c1976 : (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 194 = true))
    : ¬ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit244 : (z 244 = true) := by
    simpa [neg0, neg3] using c1984
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg2, neg0, neg3] using c1988
  have unit194 : (z 194 = true) := by
    simpa [neg4, neg3, unit244] using c2037
  simpa [unit193, neg1, unit194] using c1976

theorem derive51_3195 (z : ℕ → Bool)
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c3193 : ¬ (z 238 = true) ∨ (z 190 = true) ∨ (z 307 = true) ∨ (z 188 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true))
    (c3194 : ¬ (z 243 = true) ∨ ¬ (z 192 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    : (z 190 = true) ∨ (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit189 : (z 189 = true) := by
    simpa [neg1, neg0] using c1775
  have unit191 : ¬ (z 191 = true) := by
    simpa [neg0, unit189] using c1826
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg0] using c1875
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg0, neg8, neg1, neg3, neg5] using c3193
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit192, neg5, neg6, neg7] using c3194
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, neg5, neg4] using c1945
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, neg3] using c1887
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, neg4] using c1892
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg3] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg3] using c2762
  have unit291 : (z 291 = true) := by
    simpa [unit292, unit293] using c1841
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit287 : (z 287 = true) := by
    simpa [neg2, unit288] using c1592
  simpa [unit237, unit289, unit288, unit287] using c1645

theorem derive51_3196 (z : ℕ → Bool)
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1592 : (z 287 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 288 = true))
    (c1645 : (z 237 = true) ∨ (z 289 = true) ∨ ¬ (z 288 = true) ∨ ¬ (z 287 = true))
    : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit292 : ¬ (z 292 = true) := by
    simpa [neg0, neg4] using c1892
  have unit291 : (z 291 = true) := by
    simpa [unit292, neg0] using c1841
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg2, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit287 : (z 287 = true) := by
    simpa [neg3, unit288] using c1592
  simpa [neg1, unit289, unit288, unit287] using c1645

theorem derive51_3197 (z : ℕ → Bool)
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1889 : (z 241 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 293 = true) ∨ ¬ (z 243 = true))
    : (z 241 = true) ∨ (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, neg3] using c1834
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg3] using c2762
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg1, unit240, unit239] using c1737
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit293 : (z 293 = true) := by
    simpa [unit237, unit240, neg2, neg4] using c3196
  have unit243 : (z 243 = true) := by
    simpa [neg5, neg4, unit293] using c1945
  simpa [neg0, neg3, unit293, unit243] using c1889

theorem derive51_3198 (z : ℕ → Bool)
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2838 : ¬ (z 190 = true) ∨ (z 246 = true) ∨ ¬ (z 244 = true) ∨ (z 296 = true) ∨ ¬ (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 242 = true) ∨ (z 249 = true) ∨ (z 250 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 253 = true) ∨ (z 203 = true) ∨ (z 309 = true))
    : ¬ (z 243 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 203 = true) ∨ (z 253 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 250 = true) ∨ (z 309 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit244 : (z 244 = true) := by
    simpa [neg0, neg5] using c1984
  simpa [neg1, neg6, unit244, neg4, neg0, neg3, neg2, neg9, neg12, neg10, neg11, neg8, neg7, neg13] using c2838

theorem derive51_3199 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3195 : (z 190 = true) ∨ (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 307 = true))
    (c3197 : (z 241 = true) ∨ (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true))
    (c3198 : ¬ (z 243 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 242 = true) ∨ (z 295 = true) ∨ (z 296 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 203 = true) ∨ (z 253 = true) ∨ (z 249 = true) ∨ (z 200 = true) ∨ (z 301 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    : (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit300 : (z 300 = true) := by
    simpa [neg4, neg5] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, neg4, neg5] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg5] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg3, neg4, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg3, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg4, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg4, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg4] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg4, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg3, neg4, neg5] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg5] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg3] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg3, neg4, neg5] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit190 : (z 190 = true) := by
    simpa [neg0, neg1, neg2, unit294, unit295, unit245, unit246, neg5] using c3195
  have unit241 : (z 241 = true) := by
    simpa [neg0, neg1, neg2, unit294, unit295] using c3197
  have unit243 : ¬ (z 243 = true) := by
    simpa [unit190, neg2, unit295, unit296, unit245, unit246, unit203, unit253, unit249, unit200, unit301, neg4, unit309] using c3198
  have unit293 : ¬ (z 293 = true) := by
    simpa [unit243, unit295, unit294] using c1945
  have unit191 : (z 191 = true) := by
    simpa [unit243, neg2, unit241] using c1887
  have unit292 : ¬ (z 292 = true) := by
    simpa [unit293, unit294] using c1892
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit292, unit190, neg2] using c1838
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg0, unit189] using c1726
  have unit239 : ¬ (z 239 = true) := by
    simpa [unit240, unit241] using c1784
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit240, neg1, unit294] using c3196
  have unit238 : (z 238 = true) := by
    simpa [unit239, unit240] using c1733
  simpa [unit187, unit239, unit238, unit237] using c1687

theorem derive51_3202 (z : ℕ → Bool)
    (c1984 : (z 244 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c1988 : (z 295 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 243 = true) ∨ ¬ (z 245 = true))
    (c2037 : (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 244 = true))
    (c2031 : (z 193 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 245 = true) ∨ ¬ (z 195 = true))
    (c2076 : (z 195 = true) ∨ ¬ (z 194 = true) ∨ ¬ (z 196 = true))
    : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit244 : (z 244 = true) := by
    simpa [neg0, neg3] using c1984
  have unit193 : ¬ (z 193 = true) := by
    simpa [neg2, neg0, neg3] using c1988
  have unit194 : (z 194 = true) := by
    simpa [neg4, neg3, unit244] using c2037
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit193, unit194, neg3] using c2031
  simpa [unit195, unit194, neg1] using c2076

theorem derive51_3203 (z : ℕ → Bool)
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c1975 : (z 193 = true) ∨ (z 192 = true) ∨ (z 194 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2078 : (z 144 = true) ∨ (z 194 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 196 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2073 : (z 143 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 195 = true) ∨ ¬ (z 145 = true))
    (c2165 : (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 96 = true))
    (c2115 : (z 93 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 145 = true) ∨ ¬ (z 95 = true))
    (c2065 : (z 92 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 94 = true))
    (c2022 : (z 194 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 144 = true))
    (c2015 : (z 91 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 93 = true))
    (c1968 : (z 142 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 143 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1929 : (z 141 = true) ∨ (z 193 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c3181 : ¬ (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 140 = true) ∨ (z 141 = true) ∨ ¬ (z 91 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    : (z 193 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 96 = true) ∨ (z 194 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit195 : (z 195 = true) := by
    simpa [neg3, neg0] using c2025
  have unit192 : (z 192 = true) := by
    simpa [neg0, neg3] using c1975
  have unit145 : (z 145 = true) := by
    simpa [neg7, neg6, unit195] using c2129
  have unit144 : (z 144 = true) := by
    simpa [neg3, unit195, neg6] using c2078
  have unit95 : (z 95 = true) := by
    simpa [neg5, neg4, unit145] using c2171
  have unit143 : (z 143 = true) := by
    simpa [unit144, unit195, unit145] using c2073
  have unit94 : (z 94 = true) := by
    simpa [unit95, neg4, neg2] using c2165
  have unit93 : (z 93 = true) := by
    simpa [unit94, unit145, unit95] using c2115
  have unit92 : (z 92 = true) := by
    simpa [unit93, unit144, unit94] using c2065
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg3, unit92, unit144] using c2022
  have unit91 : (z 91 = true) := by
    simpa [unit92, unit143, unit93] using c2015
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit142, unit143] using c1968
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit142] using c1917
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit141, neg0, unit192] using c1929
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit191, unit192] using c1876
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit191] using c1825
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit190, unit140, unit141, unit91] using c3181
  simpa [unit138, unit190, unit189, neg1] using c1779

theorem derive51_3204 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3179 : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c3199 : (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3203 : (z 193 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 96 = true) ∨ (z 194 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 286 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit300 : (z 300 = true) := by
    simpa [neg4, neg5] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, neg4, neg5] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg5] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg3, neg4, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg3, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg4, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg4, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg4] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg4, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg3, neg4, neg5] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg5] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg3] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg3, neg4, neg5] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg2, neg3, neg4, neg5] using c3179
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
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg4, unit198, unit200] using c2277
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg2] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit188 : (z 188 = true) := by
    simpa [neg0, unit242, neg3, neg4, neg5] using c3199
  have unit193 : (z 193 = true) := by
    simpa [unit188, neg1, unit194, unit146, unit147, unit196, unit197] using c3203
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit194, unit193] using c2026
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit247, unit195, unit197] using c2127
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit240, neg0, unit294] using c3196
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, unit237, unit239] using c1688
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit239] using c1731
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit191] using c1825
  simpa [unit189, unit188, unit190] using c1776

theorem derive51_3205 (z : ℕ → Bool)
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3203 : (z 193 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 96 = true) ∨ (z 194 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg7, neg8] using c1934
  have unit308 : (z 308 = true) := by
    simpa [neg14] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg14, unit308] using c46
  have unit193 : (z 193 = true) := by
    simpa [neg0, neg2, neg6, neg9, neg10, neg11, neg13] using c3203
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg6, unit193] using c2026
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg12, unit195, neg13] using c2127
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, neg6, neg7, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, neg7, neg8] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg8] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg8] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg5, neg4] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg4] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, neg0] using c1735
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg1, unit308, unit288] using c1597
  have unit285 : (z 285 = true) := by
    simpa [neg1, unit287] using c1541
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit309, unit287, unit289] using c1643
  have unit284 : (z 284 = true) := by
    simpa [neg3, unit285] using c1442
  have unit234 : (z 234 = true) := by
    simpa [neg1, unit285, unit284] using c1495
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, unit239] using c1686
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : (z 184 = true) := by
    simpa [unit236, unit235, unit234] using c1537
  have unit189 : (z 189 = true) := by
    simpa [neg0, unit239, unit187] using c1732
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, neg0] using c1681
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit186] using c1576
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit236, unit184, unit186] using c1580
  have unit135 : ¬ (z 135 = true) := by
    simpa [unit237, unit185, unit187] using c1630
  have unit136 : (z 136 = true) := by
    simpa [unit135, unit134] using c1617
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit187] using c1673
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1718
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1767
  have unit190 : (z 190 = true) := by
    simpa [unit138, unit189, neg0] using c1779
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit190] using c1823
  have unit192 : ¬ (z 192 = true) := by
    simpa [unit191, unit190] using c1876
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1868
  have unit142 : ¬ (z 142 = true) := by
    simpa [unit244, unit192, neg6] using c1977
  simpa [unit141, unit140, unit142] using c1917

theorem derive51_3206 (z : ℕ → Bool)
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1737 : (z 188 = true) ∨ (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 238 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1684 : (z 238 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1633 : (z 237 = true) ∨ (z 236 = true) ∨ (z 238 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1538 : (z 286 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 234 = true) ∨ ¬ (z 236 = true))
    (c2770 : ¬ (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ ¬ (z 186 = true))
    (c1575 : (z 185 = true) ∨ (z 184 = true) ∨ (z 186 = true))
    (c1626 : (z 186 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1675 : (z 187 = true) ∨ (z 186 = true) ∨ (z 188 = true))
    : (z 241 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg0, neg6] using c1834
  have unit239 : (z 239 = true) := by
    simpa [neg0, neg6] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg5, neg4] using c1795
  have unit238 : ¬ (z 238 = true) := by
    simpa [neg1, unit240, unit239] using c1737
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg4] using c1742
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit238, unit239] using c1684
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit236 : (z 236 = true) := by
    simpa [unit237, unit238] using c1633
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg2, neg7, unit288] using c1597
  have unit285 : (z 285 = true) := by
    simpa [neg2, unit287] using c1541
  have unit284 : (z 284 = true) := by
    simpa [neg3, unit285] using c1442
  have unit234 : (z 234 = true) := by
    simpa [neg2, unit285, unit284] using c1495
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg2, unit234, unit236] using c1538
  have unit186 : ¬ (z 186 = true) := by
    simpa [unit234, neg2, unit236, unit237] using c2770
  have unit185 : (z 185 = true) := by
    simpa [unit184, unit186] using c1575
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit186, unit185] using c1626
  simpa [unit187, unit186, neg1] using c1675

theorem derive51_3207 (z : ℕ → Bool)
    (c3206 : (z 241 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 308 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1836 : (z 190 = true) ∨ (z 240 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1784 : (z 240 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 241 = true))
    (c1882 : (z 192 = true) ∨ ¬ (z 191 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 190 = true))
    (c1831 : (z 189 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 241 = true) ∨ ¬ (z 191 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1733 : (z 239 = true) ∨ (z 238 = true) ∨ (z 240 = true))
    (c1726 : (z 188 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 189 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1687 : (z 187 = true) ∨ (z 239 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 237 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c2830 : (z 188 = true) ∨ (z 197 = true) ∨ (z 194 = true) ∨ (z 246 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 184 = true) ∨ (z 236 = true) ∨ (z 187 = true) ∨ ¬ (z 190 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    : (z 240 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 197 = true) ∨ ¬ (z 308 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit241 : (z 241 = true) := by
    simpa [neg1, neg2, neg3, neg4, neg5, neg8, neg11] using c3206
  have unit191 : (z 191 = true) := by
    simpa [neg7, neg8, unit241] using c1887
  have unit190 : (z 190 = true) := by
    simpa [neg0, unit241, neg8] using c1836
  have unit290 : ¬ (z 290 = true) := by
    simpa [neg0, neg5, neg4] using c1795
  have unit239 : ¬ (z 239 = true) := by
    simpa [neg0, unit241] using c1784
  have unit192 : (z 192 = true) := by
    simpa [unit191, neg8, unit190] using c1882
  have unit189 : (z 189 = true) := by
    simpa [unit190, unit241, unit191] using c1831
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg4] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit239, neg0] using c1733
  have unit187 : ¬ (z 187 = true) := by
    simpa [neg1, unit189] using c1726
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit187, unit239, unit238] using c1687
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg2, neg11, unit288] using c1597
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit285 : (z 285 = true) := by
    simpa [neg2, unit287] using c1541
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit184 : ¬ (z 184 = true) := by
    simpa [neg1, neg10, neg6, neg9, unit189, unit192, unit191, neg7, unit236, unit187, unit190] using c2830
  have unit284 : (z 284 = true) := by
    simpa [neg3, unit285] using c1442
  have unit234 : (z 234 = true) := by
    simpa [neg2, unit285, unit284] using c1495
  simpa [unit184, unit236, unit235, unit234] using c1537

theorem derive51_3208 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3179 : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c3204 : ¬ (z 286 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3205 : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true))
    (c3206 : (z 241 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 308 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c3207 : (z 240 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ (z 246 = true) ∨ (z 197 = true) ∨ ¬ (z 308 = true))
    (c1838 : (z 292 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1775 : (z 189 = true) ∨ (z 188 = true) ∨ (z 190 = true))
    (c1826 : (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 191 = true))
    : ¬ (z 96 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit300 : (z 300 = true) := by
    simpa [neg4, neg5] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg5] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg5, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg3, neg4, neg5] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg5] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg3, neg4, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg3, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg4, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg4, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg4, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg4] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg4, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg3, neg4, neg5] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg5] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg3] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg3, neg4, neg5] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg2, neg3, neg4, neg5] using c3179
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
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg4, unit198, unit200] using c2277
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg2] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit286 : ¬ (z 286 = true) := by
    simpa [neg0, neg2, neg3, neg4, neg5] using c3204
  have unit188 : ¬ (z 188 = true) := by
    simpa [unit286, neg0, neg1, unit291, unit292, unit194, unit243, unit242, unit146, unit147, unit196, unit247, unit197, neg5] using c3205
  have unit241 : (z 241 = true) := by
    simpa [unit188, unit286, neg1, unit291, unit292, unit242, unit308] using c3206
  have unit191 : (z 191 = true) := by
    simpa [unit243, unit242, unit241] using c1887
  have unit240 : (z 240 = true) := by
    simpa [unit188, unit286, neg1, unit291, unit292, unit194, unit243, unit242, unit246, unit197, unit308] using c3207
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit292, unit240, unit242] using c1838
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit190] using c1775
  simpa [unit190, unit189, unit191] using c1826

theorem derive51_3209 (z : ℕ → Bool)
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3206 : (z 241 = true) ∨ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 308 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1541 : (z 286 = true) ∨ (z 285 = true) ∨ (z 287 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1442 : (z 284 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 285 = true))
    (c1495 : (z 234 = true) ∨ (z 286 = true) ∨ ¬ (z 285 = true) ∨ ¬ (z 284 = true))
    (c1634 : (z 237 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 238 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1583 : (z 236 = true) ∨ (z 235 = true) ∨ (z 237 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c1681 : (z 186 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 188 = true))
    (c1537 : (z 184 = true) ∨ (z 236 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 234 = true))
    (c1576 : (z 185 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1580 : (z 236 = true) ∨ ¬ (z 134 = true) ∨ ¬ (z 184 = true) ∨ ¬ (z 186 = true))
    (c1630 : (z 237 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 187 = true))
    (c1617 : (z 135 = true) ∨ (z 134 = true) ∨ (z 136 = true))
    (c1673 : (z 135 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 137 = true))
    (c1718 : (z 137 = true) ∨ ¬ (z 136 = true) ∨ ¬ (z 138 = true))
    (c1767 : (z 138 = true) ∨ (z 137 = true) ∨ (z 139 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    : (z 286 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit240 : ¬ (z 240 = true) := by
    simpa [neg1, neg8] using c1834
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg5, neg4] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg4] using c1742
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit239 : (z 239 = true) := by
    simpa [neg1, neg8] using c2762
  have unit308 : (z 308 = true) := by
    simpa [neg9] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg9, unit308] using c46
  have unit188 : (z 188 = true) := by
    simpa [neg1, neg0, neg3, neg4, neg5, neg8, unit308] using c3206
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg0, unit308, unit288] using c1597
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, unit188] using c1735
  have unit285 : (z 285 = true) := by
    simpa [neg0, unit287] using c1541
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit309, unit287, unit289] using c1643
  have unit284 : (z 284 = true) := by
    simpa [neg3, unit285] using c1442
  have unit234 : (z 234 = true) := by
    simpa [neg0, unit285, unit284] using c1495
  have unit236 : ¬ (z 236 = true) := by
    simpa [unit237, unit238] using c1634
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, unit239] using c1686
  have unit235 : (z 235 = true) := by
    simpa [unit236, unit237] using c1583
  have unit189 : (z 189 = true) := by
    simpa [unit188, unit239, unit187] using c1732
  have unit186 : (z 186 = true) := by
    simpa [unit187, unit238, unit188] using c1681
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
  have unit137 : ¬ (z 137 = true) := by
    simpa [unit135, unit136, unit187] using c1673
  have unit138 : ¬ (z 138 = true) := by
    simpa [unit137, unit136] using c1718
  have unit139 : (z 139 = true) := by
    simpa [unit138, unit137] using c1767
  have unit190 : (z 190 = true) := by
    simpa [unit138, unit189, unit188] using c1779
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, unit190] using c1823
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg2, unit190] using c1876
  have unit141 : ¬ (z 141 = true) := by
    simpa [unit140, unit139] using c1868
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg7, unit192, neg6] using c1977
  simpa [unit141, unit140, unit142] using c1917

theorem derive51_3210 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3179 : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true))
    (c3208 : ¬ (z 96 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c3209 : (z 286 = true) ∨ (z 241 = true) ∨ (z 191 = true) ∨ ¬ (z 283 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 244 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c3199 : (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 283 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg2, neg3, neg4] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg2, neg3, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg3] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg3, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg2, neg3, neg4] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg2] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg2, neg3, neg4] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3179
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
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg3, unit198, unit200] using c2277
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg1] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit99 : (z 99 = true) := by
    simpa [unit151, unit150, neg1] using c2371
  have unit98 : (z 98 = true) := by
    simpa [unit148, neg1, unit150] using c2320
  have unit97 : (z 97 = true) := by
    simpa [unit98, neg1, unit99] using c2315
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3208
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit95, unit147, unit146] using c2171
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit286 : (z 286 = true) := by
    simpa [unit241, unit191, neg0, unit291, unit292, unit194, unit244, unit242, neg4] using c3209
  have unit188 : (z 188 = true) := by
    simpa [unit286, unit242, neg2, neg3, neg4] using c3199
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit240, unit286, unit294] using c3196
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, unit237, unit239] using c1688
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit239] using c1731
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit191] using c1825
  simpa [unit189, unit188, unit190] using c1776

theorem derive51_3211 (z : ℕ → Bool)
    (c3147 : (z 300 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c3177 : ¬ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3165 : (z 208 = true) ∨ (z 307 = true))
    (c2693 : (z 257 = true) ∨ (z 258 = true))
    (c3112 : (z 257 = true) ∨ ¬ (z 256 = true))
    (c2557 : (z 256 = true) ∨ (z 259 = true))
    (c144 : (z 207 = true) ∨ (z 257 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 259 = true))
    (c139 : (z 206 = true) ∨ ¬ (z 207 = true) ∨ ¬ (z 258 = true) ∨ ¬ (z 208 = true))
    (c3173 : ¬ (z 205 = true) ∨ ¬ (z 206 = true) ∨ (z 257 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 309 = true))
    (c30 : (z 205 = true) ∨ ¬ (z 255 = true) ∨ ¬ (z 206 = true))
    (c2533 : (z 255 = true) ∨ (z 254 = true) ∨ (z 205 = true))
    (c37 : (z 256 = true) ∨ (z 306 = true) ∨ (z 257 = true))
    (c2545 : (z 255 = true) ∨ (z 256 = true) ∨ ¬ (z 306 = true) ∨ ¬ (z 305 = true))
    (c2492 : (z 305 = true) ∨ ¬ (z 304 = true) ∨ ¬ (z 306 = true))
    (c2438 : (z 304 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 252 = true) ∨ ¬ (z 254 = true))
    (c2333 : (z 251 = true) ∨ (z 250 = true) ∨ (z 252 = true))
    (c2284 : (z 250 = true) ∨ ¬ (z 249 = true) ∨ ¬ (z 251 = true))
    (c2441 : (z 304 = true) ∨ (z 303 = true) ∨ (z 305 = true))
    (c2395 : (z 252 = true) ∨ (z 304 = true) ∨ ¬ (z 303 = true) ∨ ¬ (z 302 = true))
    (c2295 : (z 250 = true) ∨ (z 302 = true) ∨ ¬ (z 301 = true) ∨ ¬ (z 300 = true))
    (c2245 : (z 249 = true) ∨ (z 301 = true) ∨ ¬ (z 300 = true) ∨ ¬ (z 299 = true))
    (c2192 : (z 299 = true) ∨ ¬ (z 298 = true) ∨ ¬ (z 300 = true))
    (c2141 : (z 298 = true) ∨ (z 297 = true) ∨ (z 299 = true))
    (c2233 : (z 249 = true) ∨ (z 248 = true) ∨ (z 250 = true))
    (c2335 : (z 302 = true) ∨ (z 250 = true) ∨ (z 252 = true) ∨ ¬ (z 200 = true))
    (c3175 : (z 257 = true) ∨ ¬ (z 151 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2384 : (z 252 = true) ∨ ¬ (z 251 = true) ∨ ¬ (z 253 = true))
    (c3149 : (z 301 = true) ∨ ¬ (z 254 = true) ∨ (z 253 = true) ∨ ¬ (z 203 = true) ∨ ¬ (z 300 = true) ∨ (z 307 = true))
    (c2429 : (z 151 = true) ∨ (z 203 = true) ∨ ¬ (z 202 = true) ∨ ¬ (z 201 = true))
    (c2325 : (z 200 = true) ∨ (z 199 = true) ∨ (z 201 = true))
    (c3178 : (z 150 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2796 : ¬ (z 197 = true) ∨ ¬ (z 150 = true) ∨ (z 249 = true) ∨ ¬ (z 199 = true) ∨ (z 200 = true))
    (c2187 : (z 197 = true) ∨ (z 249 = true) ∨ ¬ (z 248 = true) ∨ ¬ (z 247 = true))
    (c2134 : (z 247 = true) ∨ ¬ (z 246 = true) ∨ ¬ (z 248 = true))
    (c2095 : (z 246 = true) ∨ (z 298 = true) ∨ ¬ (z 297 = true) ∨ ¬ (z 296 = true))
    (c2042 : (z 296 = true) ∨ ¬ (z 295 = true) ∨ ¬ (z 297 = true))
    (c1991 : (z 295 = true) ∨ (z 294 = true) ∨ (z 296 = true))
    (c2083 : (z 246 = true) ∨ (z 245 = true) ∨ (z 247 = true))
    (c3179 : ¬ (z 198 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2175 : (z 197 = true) ∨ (z 196 = true) ∨ (z 198 = true))
    (c3202 : ¬ (z 243 = true) ∨ ¬ (z 196 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true))
    (c1945 : (z 243 = true) ∨ (z 295 = true) ∨ ¬ (z 294 = true) ∨ ¬ (z 293 = true))
    (c1892 : (z 293 = true) ∨ ¬ (z 292 = true) ∨ ¬ (z 294 = true))
    (c1841 : (z 292 = true) ∨ (z 291 = true) ∨ (z 293 = true))
    (c2277 : (z 250 = true) ∨ (z 198 = true) ∨ (z 200 = true) ∨ ¬ (z 148 = true))
    (c2268 : (z 148 = true) ∨ ¬ (z 147 = true) ∨ ¬ (z 149 = true))
    (c2217 : (z 147 = true) ∨ (z 146 = true) ∨ (z 148 = true))
    (c3180 : (z 242 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 294 = true) ∨ (z 295 = true) ∨ ¬ (z 245 = true) ∨ (z 246 = true) ∨ (z 197 = true))
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c2035 : (z 296 = true) ∨ (z 244 = true) ∨ (z 246 = true) ∨ ¬ (z 194 = true))
    (c2371 : (z 99 = true) ∨ (z 151 = true) ∨ ¬ (z 150 = true) ∨ ¬ (z 149 = true))
    (c2320 : (z 98 = true) ∨ (z 148 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 150 = true))
    (c2315 : (z 97 = true) ∨ ¬ (z 98 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 99 = true))
    (c3199 : (z 188 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c3204 : ¬ (z 286 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c3196 : (z 293 = true) ∨ (z 237 = true) ∨ (z 240 = true) ∨ ¬ (z 286 = true) ∨ ¬ (z 294 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1688 : (z 289 = true) ∨ ¬ (z 187 = true) ∨ ¬ (z 237 = true) ∨ ¬ (z 239 = true))
    (c1731 : (z 187 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 189 = true))
    (c1825 : (z 190 = true) ∨ (z 189 = true) ∨ (z 191 = true))
    (c1776 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    : ¬ (z 286 = true) ∨ ¬ (z 149 = true) ∨ ¬ (z 202 = true) ∨ (z 250 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit300 : (z 300 = true) := by
    simpa [neg3, neg4] using c3147
  have unit308 : (z 308 = true) := by
    simpa [neg4] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg4, unit308] using c46
  have unit257 : ¬ (z 257 = true) := by
    simpa [neg2, neg3, neg4] using c3177
  have unit208 : (z 208 = true) := by
    simpa [neg4] using c3165
  have unit258 : (z 258 = true) := by
    simpa [unit257] using c2693
  have unit256 : ¬ (z 256 = true) := by
    simpa [unit257] using c3112
  have unit259 : (z 259 = true) := by
    simpa [unit256] using c2557
  have unit207 : (z 207 = true) := by
    simpa [unit257, unit258, unit259] using c144
  have unit206 : (z 206 = true) := by
    simpa [unit207, unit258, unit208] using c139
  have unit205 : ¬ (z 205 = true) := by
    simpa [unit206, unit257, neg2, neg3, unit309] using c3173
  have unit255 : ¬ (z 255 = true) := by
    simpa [unit205, unit206] using c30
  have unit254 : (z 254 = true) := by
    simpa [unit255, unit205] using c2533
  have unit306 : (z 306 = true) := by
    simpa [unit256, unit257] using c37
  have unit305 : ¬ (z 305 = true) := by
    simpa [unit255, unit256, unit306] using c2545
  have unit304 : ¬ (z 304 = true) := by
    simpa [unit305, unit306] using c2492
  have unit252 : ¬ (z 252 = true) := by
    simpa [unit304, neg2, unit254] using c2438
  have unit251 : (z 251 = true) := by
    simpa [neg3, unit252] using c2333
  have unit249 : ¬ (z 249 = true) := by
    simpa [neg3, unit251] using c2284
  have unit303 : (z 303 = true) := by
    simpa [unit304, unit305] using c2441
  have unit302 : ¬ (z 302 = true) := by
    simpa [unit252, unit304, unit303] using c2395
  have unit301 : ¬ (z 301 = true) := by
    simpa [neg3, unit302, unit300] using c2295
  have unit299 : ¬ (z 299 = true) := by
    simpa [unit249, unit301, unit300] using c2245
  have unit298 : ¬ (z 298 = true) := by
    simpa [unit299, unit300] using c2192
  have unit297 : (z 297 = true) := by
    simpa [unit298, unit299] using c2141
  have unit248 : (z 248 = true) := by
    simpa [unit249, neg3] using c2233
  have unit200 : ¬ (z 200 = true) := by
    simpa [unit302, neg3, unit252] using c2335
  have unit151 : ¬ (z 151 = true) := by
    simpa [unit257, neg2, neg3, neg4] using c3175
  have unit253 : ¬ (z 253 = true) := by
    simpa [unit252, unit251] using c2384
  have unit203 : ¬ (z 203 = true) := by
    simpa [unit301, unit254, unit253, unit300, neg4] using c3149
  have unit201 : ¬ (z 201 = true) := by
    simpa [unit151, unit203, neg2] using c2429
  have unit199 : (z 199 = true) := by
    simpa [unit200, unit201] using c2325
  have unit150 : (z 150 = true) := by
    simpa [neg2, neg3, neg4] using c3178
  have unit197 : ¬ (z 197 = true) := by
    simpa [unit150, unit249, unit199, unit200] using c2796
  have unit247 : ¬ (z 247 = true) := by
    simpa [unit197, unit249, unit248] using c2187
  have unit246 : ¬ (z 246 = true) := by
    simpa [unit247, unit248] using c2134
  have unit296 : ¬ (z 296 = true) := by
    simpa [unit246, unit298, unit297] using c2095
  have unit295 : ¬ (z 295 = true) := by
    simpa [unit296, unit297] using c2042
  have unit294 : (z 294 = true) := by
    simpa [unit295, unit296] using c1991
  have unit245 : (z 245 = true) := by
    simpa [unit246, unit247] using c2083
  have unit198 : ¬ (z 198 = true) := by
    simpa [neg1, neg2, neg3, neg4] using c3179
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
  have unit148 : ¬ (z 148 = true) := by
    simpa [neg3, unit198, unit200] using c2277
  have unit147 : ¬ (z 147 = true) := by
    simpa [unit148, neg1] using c2268
  have unit146 : (z 146 = true) := by
    simpa [unit147, unit148] using c2217
  have unit242 : (z 242 = true) := by
    simpa [unit146, unit196, unit294, unit295, unit245, unit246, unit197] using c3180
  have unit244 : ¬ (z 244 = true) := by
    simpa [unit243, unit242] using c1934
  have unit194 : ¬ (z 194 = true) := by
    simpa [unit296, unit244, unit246] using c2035
  have unit99 : (z 99 = true) := by
    simpa [unit151, unit150, neg1] using c2371
  have unit98 : (z 98 = true) := by
    simpa [unit148, neg1, unit150] using c2320
  have unit97 : (z 97 = true) := by
    simpa [unit98, neg1, unit99] using c2315
  have unit188 : (z 188 = true) := by
    simpa [neg0, unit242, neg2, neg3, neg4] using c3199
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg0, neg1, neg2, neg3, neg4] using c3204
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, unit97] using c2210
  have unit145 : ¬ (z 145 = true) := by
    simpa [unit95, unit147, unit146] using c2171
  have unit195 : ¬ (z 195 = true) := by
    simpa [unit145, unit197, unit196] using c2129
  have unit193 : (z 193 = true) := by
    simpa [unit194, unit195] using c2025
  have unit191 : ¬ (z 191 = true) := by
    simpa [unit193, unit194, unit243, unit145] using c2763
  have unit241 : ¬ (z 241 = true) := by
    simpa [unit191, unit243, unit242] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, unit242] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, unit242] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, unit292, unit291] using c1795
  have unit237 : (z 237 = true) := by
    simpa [unit293, unit240, neg0, unit294] using c3196
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, unit291] using c1742
  have unit187 : ¬ (z 187 = true) := by
    simpa [unit289, unit237, unit239] using c1688
  have unit189 : ¬ (z 189 = true) := by
    simpa [unit187, unit188, unit239] using c1731
  have unit190 : (z 190 = true) := by
    simpa [unit189, unit191] using c1825
  simpa [unit189, unit188, unit190] using c1776

theorem derive51_3212 (z : ℕ → Bool)
    (c1876 : (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 192 = true))
    (c1829 : (z 139 = true) ∨ (z 191 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 189 = true))
    (c1780 : (z 240 = true) ∨ ¬ (z 138 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 190 = true))
    (c1977 : (z 244 = true) ∨ (z 192 = true) ∨ (z 194 = true) ∨ ¬ (z 142 = true))
    (c1823 : (z 138 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 190 = true) ∨ ¬ (z 140 = true))
    (c1917 : (z 141 = true) ∨ (z 140 = true) ∨ (z 142 = true))
    (c1868 : (z 140 = true) ∨ ¬ (z 139 = true) ∨ ¬ (z 141 = true))
    : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ (z 244 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit192 : ¬ (z 192 = true) := by
    simpa [neg3, neg0] using c1876
  have unit139 : (z 139 = true) := by
    simpa [neg3, neg0, neg1] using c1829
  have unit138 : ¬ (z 138 = true) := by
    simpa [neg2, neg4, neg0] using c1780
  have unit142 : ¬ (z 142 = true) := by
    simpa [neg6, unit192, neg5] using c1977
  have unit140 : ¬ (z 140 = true) := by
    simpa [unit138, unit139, neg0] using c1823
  have unit141 : (z 141 = true) := by
    simpa [unit140, unit142] using c1917
  simpa [unit140, unit139, unit141] using c1868

theorem derive51_3213 (z : ℕ → Bool)
    (c2025 : (z 194 = true) ∨ (z 193 = true) ∨ (z 195 = true))
    (c3203 : (z 193 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 96 = true) ∨ (z 194 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true))
    (c2129 : (z 145 = true) ∨ (z 197 = true) ∨ ¬ (z 196 = true) ∨ ¬ (z 195 = true))
    (c2210 : (z 96 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 97 = true))
    (c2171 : (z 95 = true) ∨ (z 147 = true) ∨ ¬ (z 146 = true) ∨ ¬ (z 145 = true))
    : (z 193 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit195 : (z 195 = true) := by
    simpa [neg2, neg0] using c2025
  have unit96 : ¬ (z 96 = true) := by
    simpa [neg0, neg1, neg2, neg4, neg5, neg6, neg7] using c3203
  have unit145 : (z 145 = true) := by
    simpa [neg7, neg6, unit195] using c2129
  have unit95 : ¬ (z 95 = true) := by
    simpa [unit96, neg3] using c2210
  simpa [unit95, neg5, neg4, unit145] using c2171

theorem derive51_3214 (z : ℕ → Bool)
    (c1934 : (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 244 = true))
    (c3104 : (z 308 = true) ∨ (z 307 = true))
    (c46 : (z 307 = true) ∨ ¬ (z 309 = true) ∨ ¬ (z 308 = true))
    (c1887 : (z 191 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 241 = true))
    (c1834 : (z 241 = true) ∨ ¬ (z 240 = true) ∨ ¬ (z 242 = true))
    (c2762 : (z 241 = true) ∨ (z 239 = true) ∨ ¬ (z 242 = true))
    (c1795 : (z 240 = true) ∨ (z 292 = true) ∨ ¬ (z 291 = true) ∨ ¬ (z 290 = true))
    (c1742 : (z 290 = true) ∨ ¬ (z 289 = true) ∨ ¬ (z 291 = true))
    (c1735 : (z 290 = true) ∨ (z 238 = true) ∨ (z 240 = true) ∨ ¬ (z 188 = true))
    (c1691 : (z 289 = true) ∨ (z 288 = true) ∨ (z 290 = true))
    (c1597 : (z 286 = true) ∨ ¬ (z 287 = true) ∨ ¬ (z 308 = true) ∨ ¬ (z 288 = true))
    (c1643 : (z 309 = true) ∨ (z 287 = true) ∨ (z 289 = true) ∨ ¬ (z 237 = true))
    (c1686 : (z 187 = true) ∨ (z 237 = true) ∨ ¬ (z 238 = true) ∨ ¬ (z 239 = true))
    (c1732 : (z 189 = true) ∨ ¬ (z 188 = true) ∨ ¬ (z 239 = true) ∨ ¬ (z 187 = true))
    (c3212 : ¬ (z 190 = true) ∨ ¬ (z 189 = true) ∨ (z 240 = true) ∨ (z 191 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ (z 244 = true))
    (c1875 : (z 191 = true) ∨ (z 190 = true) ∨ (z 192 = true))
    (c1779 : (z 138 = true) ∨ (z 190 = true) ∨ ¬ (z 189 = true) ∨ ¬ (z 188 = true))
    (c1928 : (z 141 = true) ∨ (z 191 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 193 = true))
    (c1979 : (z 142 = true) ∨ (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 192 = true))
    (c1974 : (z 143 = true) ∨ ¬ (z 142 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 141 = true))
    (c1923 : (z 140 = true) ∨ ¬ (z 141 = true) ∨ ¬ (z 192 = true) ∨ ¬ (z 142 = true))
    (c2929 : ¬ (z 138 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 140 = true) ∨ (z 190 = true) ∨ ¬ (z 141 = true) ∨ (z 191 = true))
    (c2021 : (z 92 = true) ∨ (z 144 = true) ∨ ¬ (z 143 = true) ∨ ¬ (z 142 = true))
    : (z 191 = true) ∨ (z 144 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit244 : ¬ (z 244 = true) := by
    simpa [neg8, neg9] using c1934
  have unit308 : (z 308 = true) := by
    simpa [neg10] using c3104
  have unit309 : ¬ (z 309 = true) := by
    simpa [neg10, unit308] using c46
  have unit241 : ¬ (z 241 = true) := by
    simpa [neg0, neg8, neg9] using c1887
  have unit240 : ¬ (z 240 = true) := by
    simpa [unit241, neg9] using c1834
  have unit239 : (z 239 = true) := by
    simpa [unit241, neg9] using c2762
  have unit290 : ¬ (z 290 = true) := by
    simpa [unit240, neg6, neg5] using c1795
  have unit289 : ¬ (z 289 = true) := by
    simpa [unit290, neg5] using c1742
  have unit238 : (z 238 = true) := by
    simpa [unit290, unit240, neg3] using c1735
  have unit288 : (z 288 = true) := by
    simpa [unit289, unit290] using c1691
  have unit287 : ¬ (z 287 = true) := by
    simpa [neg4, unit308, unit288] using c1597
  have unit237 : ¬ (z 237 = true) := by
    simpa [unit309, unit287, unit289] using c1643
  have unit187 : (z 187 = true) := by
    simpa [unit237, unit238, unit239] using c1686
  have unit189 : (z 189 = true) := by
    simpa [neg3, unit239, unit187] using c1732
  have unit190 : ¬ (z 190 = true) := by
    simpa [unit189, unit240, neg0, neg3, neg7, unit244] using c3212
  have unit192 : (z 192 = true) := by
    simpa [neg0, unit190] using c1875
  have unit138 : (z 138 = true) := by
    simpa [unit190, unit189, neg3] using c1779
  have unit141 : (z 141 = true) := by
    simpa [neg0, unit192, neg2] using c1928
  have unit142 : (z 142 = true) := by
    simpa [neg7, neg2, unit192] using c1979
  have unit143 : (z 143 = true) := by
    simpa [unit142, neg2, unit141] using c1974
  have unit140 : (z 140 = true) := by
    simpa [unit141, unit192, unit142] using c1923
  have unit92 : ¬ (z 92 = true) := by
    simpa [unit138, unit140, unit190, unit141, neg0] using c2929
  simpa [unit92, neg1, unit143, unit142] using c2021

theorem derive51_3215 (z : ℕ → Bool)
    (c3213 : (z 193 = true) ∨ ¬ (z 188 = true) ∨ (z 194 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 197 = true))
    (c2026 : (z 194 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 195 = true))
    (c2127 : (z 247 = true) ∨ (z 195 = true) ∨ (z 197 = true) ∨ ¬ (z 145 = true))
    (c2118 : (z 145 = true) ∨ ¬ (z 144 = true) ∨ ¬ (z 146 = true))
    (c3214 : (z 191 = true) ∨ (z 144 = true) ∨ ¬ (z 193 = true) ∨ ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ (z 307 = true))
    (c2763 : ¬ (z 191 = true) ∨ ¬ (z 193 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ (z 145 = true))
    : ¬ (z 188 = true) ∨ (z 286 = true) ∨ ¬ (z 291 = true) ∨ (z 292 = true) ∨ (z 194 = true) ∨ (z 243 = true) ∨ ¬ (z 242 = true) ∨ ¬ (z 97 = true) ∨ ¬ (z 146 = true) ∨ (z 147 = true) ∨ ¬ (z 196 = true) ∨ (z 247 = true) ∨ (z 197 = true) ∨ (z 307 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit193 : (z 193 = true) := by
    simpa [neg0, neg4, neg7, neg8, neg9, neg10, neg12] using c3213
  have unit195 : ¬ (z 195 = true) := by
    simpa [neg4, unit193] using c2026
  have unit145 : ¬ (z 145 = true) := by
    simpa [neg11, unit195, neg12] using c2127
  have unit144 : ¬ (z 144 = true) := by
    simpa [unit145, neg8] using c2118
  have unit191 : (z 191 = true) := by
    simpa [unit144, unit193, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg13] using c3214
  simpa [unit191, unit193, neg4, neg5, unit145] using c2763

theorem derive51_3216 (z : ℕ → Bool)
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c1334 : (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 232 = true))
    (c1386 : (z 181 = true) ∨ (z 231 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 233 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1237 : (z 178 = true) ∨ (z 230 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true))
    (c1381 : (z 180 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 232 = true) ∨ ¬ (z 182 = true))
    (c1473 : (z 131 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 133 = true))
    (c1276 : (z 179 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 180 = true))
    (c1423 : (z 130 = true) ∨ ¬ (z 131 = true) ∨ ¬ (z 182 = true) ∨ ¬ (z 132 = true))
    (c1330 : (z 231 = true) ∨ ¬ (z 129 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 181 = true))
    (c1373 : (z 129 = true) ∨ ¬ (z 130 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 131 = true))
    : ¬ (z 232 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ (z 184 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 234 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit182 : (z 182 = true) := by
    simpa [neg8, neg3, neg0] using c1437
  have unit230 : ¬ (z 230 = true) := by
    simpa [neg7, neg0] using c1334
  have unit181 : (z 181 = true) := by
    simpa [neg7, neg0, neg3] using c1386
  have unit132 : (z 132 = true) := by
    simpa [neg4, neg2, unit182] using c1479
  have unit178 : (z 178 = true) := by
    simpa [unit230, neg5, neg6] using c1237
  have unit180 : (z 180 = true) := by
    simpa [unit181, neg0, unit182] using c1381
  have unit131 : (z 131 = true) := by
    simpa [unit132, neg2, neg1] using c1473
  have unit179 : (z 179 = true) := by
    simpa [unit178, unit180] using c1276
  have unit130 : (z 130 = true) := by
    simpa [unit131, unit182, unit132] using c1423
  have unit129 : ¬ (z 129 = true) := by
    simpa [neg7, unit179, unit181] using c1330
  simpa [unit129, unit130, unit181, unit131] using c1373

theorem derive51_3217 (z : ℕ → Bool)
    (c1435 : (z 284 = true) ∨ (z 232 = true) ∨ (z 234 = true) ∨ ¬ (z 182 = true))
    (c1333 : (z 231 = true) ∨ (z 230 = true) ∨ (z 232 = true))
    (c1426 : (z 182 = true) ∨ ¬ (z 181 = true) ∨ ¬ (z 183 = true))
    (c1238 : (z 280 = true) ∨ ¬ (z 178 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 230 = true))
    (c1287 : (z 179 = true) ∨ (z 231 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 229 = true))
    (c1375 : (z 181 = true) ∨ (z 180 = true) ∨ (z 182 = true))
    (c1281 : (z 178 = true) ∨ ¬ (z 179 = true) ∨ ¬ (z 230 = true) ∨ ¬ (z 180 = true))
    : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ (z 234 = true) ∨ (z 284 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit182 : ¬ (z 182 = true) := by
    simpa [neg7, neg0, neg6] using c1435
  have unit230 : (z 230 = true) := by
    simpa [neg4, neg0] using c1333
  have unit181 : ¬ (z 181 = true) := by
    simpa [unit182, neg1] using c1426
  have unit178 : ¬ (z 178 = true) := by
    simpa [neg5, neg3, unit230] using c1238
  have unit179 : (z 179 = true) := by
    simpa [neg4, unit230, neg2] using c1287
  have unit180 : (z 180 = true) := by
    simpa [unit181, unit182] using c1375
  simpa [unit178, unit179, unit230, unit180] using c1281

theorem derive51_3218 (z : ℕ → Bool)
    (c1536 : (z 184 = true) ∨ (z 234 = true) ∨ ¬ (z 235 = true) ∨ ¬ (z 236 = true))
    (c1581 : (z 184 = true) ∨ ¬ (z 185 = true) ∨ ¬ (z 236 = true) ∨ ¬ (z 186 = true))
    (c1483 : (z 234 = true) ∨ (z 233 = true) ∨ (z 235 = true))
    (c1627 : (z 237 = true) ∨ (z 185 = true) ∨ (z 187 = true) ∨ ¬ (z 135 = true))
    (c1525 : (z 184 = true) ∨ (z 183 = true) ∨ (z 185 = true))
    (c3217 : (z 232 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ (z 234 = true) ∨ (z 284 = true))
    (c1437 : (z 182 = true) ∨ (z 234 = true) ∨ ¬ (z 233 = true) ∨ ¬ (z 232 = true))
    (c3216 : ¬ (z 232 = true) ∨ ¬ (z 133 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 233 = true) ∨ (z 184 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 234 = true))
    (c1479 : (z 132 = true) ∨ (z 184 = true) ∨ ¬ (z 183 = true) ∨ ¬ (z 182 = true))
    (c1518 : (z 133 = true) ∨ ¬ (z 132 = true) ∨ ¬ (z 134 = true))
    (c1567 : (z 134 = true) ∨ (z 133 = true) ∨ (z 135 = true))
    : (z 184 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ ¬ (z 186 = true) ∨ (z 187 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit235 : ¬ (z 235 = true) := by
    simpa [neg0, neg7, neg9] using c1536
  have unit185 : ¬ (z 185 = true) := by
    simpa [neg0, neg9, neg5] using c1581
  have unit233 : (z 233 = true) := by
    simpa [neg7, unit235] using c1483
  have unit135 : ¬ (z 135 = true) := by
    simpa [neg10, unit185, neg6] using c1627
  have unit183 : (z 183 = true) := by
    simpa [neg0, unit185] using c1525
  have unit232 : (z 232 = true) := by
    simpa [unit183, neg1, neg2, neg3, neg4, neg7, neg8] using c3217
  have unit182 : (z 182 = true) := by
    simpa [neg7, unit233, unit232] using c1437
  have unit133 : ¬ (z 133 = true) := by
    simpa [unit232, unit183, unit233, neg0, neg1, neg2, neg3, neg7] using c3216
  have unit132 : (z 132 = true) := by
    simpa [neg0, unit183, unit182] using c1479
  have unit134 : ¬ (z 134 = true) := by
    simpa [unit133, unit132] using c1518
  simpa [unit134, unit133, unit135] using c1567

theorem derive51_3219 (z : ℕ → Bool)
    (c3013 : (z 136 = true) ∨ ¬ (z 135 = true) ∨ (z 138 = true))
    (c1672 : (z 187 = true) ∨ ¬ (z 85 = true) ∨ ¬ (z 135 = true) ∨ ¬ (z 137 = true))
    (c1721 : (z 86 = true) ∨ (z 138 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 136 = true))
    (c1715 : (z 85 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 137 = true) ∨ ¬ (z 87 = true))
    (c1760 : (z 87 = true) ∨ ¬ (z 86 = true) ∨ ¬ (z 88 = true))
    : ¬ (z 135 = true) ∨ ¬ (z 88 = true) ∨ ¬ (z 137 = true) ∨ (z 138 = true) ∨ (z 187 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit136 : (z 136 = true) := by
    simpa [neg0, neg3] using c3013
  have unit85 : ¬ (z 85 = true) := by
    simpa [neg4, neg0, neg2] using c1672
  have unit86 : (z 86 = true) := by
    simpa [neg3, neg2, unit136] using c1721
  have unit87 : ¬ (z 87 = true) := by
    simpa [unit85, unit86, neg2] using c1715
  simpa [unit87, unit86, neg1] using c1760

theorem derive51_3220 (z : ℕ → Bool)
    (c1391 : (z 283 = true) ∨ (z 282 = true) ∨ (z 284 = true))
    (c1345 : (z 231 = true) ∨ (z 283 = true) ∨ ¬ (z 282 = true) ∨ ¬ (z 281 = true))
    (c1292 : (z 281 = true) ∨ ¬ (z 280 = true) ∨ ¬ (z 282 = true))
    (c1241 : (z 280 = true) ∨ (z 279 = true) ∨ (z 281 = true))
    (c1142 : (z 278 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 279 = true))
    (c1094 : (z 226 = true) ∨ (z 276 = true) ∨ ¬ (z 277 = true) ∨ ¬ (z 278 = true))
    (c1195 : (z 228 = true) ∨ (z 280 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 278 = true))
    (c1134 : (z 227 = true) ∨ ¬ (z 226 = true) ∨ ¬ (z 228 = true))
    (c1190 : (z 229 = true) ∨ ¬ (z 228 = true) ∨ ¬ (z 279 = true) ∨ ¬ (z 227 = true))
    (c3218 : (z 184 = true) ∨ ¬ (z 229 = true) ∨ ¬ (z 228 = true) ∨ (z 231 = true) ∨ (z 280 = true) ∨ ¬ (z 186 = true) ∨ (z 187 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true))
    : (z 231 = true) ∨ (z 184 = true) ∨ ¬ (z 186 = true) ∨ (z 187 = true) ∨ (z 234 = true) ∨ (z 284 = true) ∨ ¬ (z 236 = true) ∨ (z 237 = true) ∨ (z 283 = true) ∨ ¬ (z 277 = true) ∨ (z 276 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit282 : (z 282 = true) := by
    simpa [neg8, neg5] using c1391
  have unit281 : ¬ (z 281 = true) := by
    simpa [neg0, neg8, unit282] using c1345
  have unit280 : ¬ (z 280 = true) := by
    simpa [unit281, unit282] using c1292
  have unit279 : (z 279 = true) := by
    simpa [unit280, unit281] using c1241
  have unit278 : (z 278 = true) := by
    simpa [neg9, unit279] using c1142
  have unit226 : (z 226 = true) := by
    simpa [neg10, neg9, unit278] using c1094
  have unit228 : (z 228 = true) := by
    simpa [unit280, unit279, unit278] using c1195
  have unit227 : (z 227 = true) := by
    simpa [unit226, unit228] using c1134
  have unit229 : (z 229 = true) := by
    simpa [unit228, unit279, unit227] using c1190
  simpa [neg1, unit229, unit228, neg0, unit280, neg2, neg3, neg4, neg5, neg6, neg7] using c3218
