import Pascal199Case_22_0

import Pascal199Observable

namespace Pascal199Wiring_22_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-3],![0,0,3,-2],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-2,1],![0,1,-2,3],![0,1,-1,-3],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,-1,2],![0,1,0,-3],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-3],![0,1,2,-1],![0,1,3,-3],![0,1,3,-2],![0,1,3,-1],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,0],![0,2,-1,1],![0,2,-1,3],![0,2,0,-3],![0,2,1,-2],![0,2,1,-1],![0,2,2,-3],![0,2,2,-1],![0,2,3,-2],![0,2,3,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-3],![0,3,1,-2],![0,3,2,-3],![0,3,3,-2],![0,3,3,-1],![0,4,1,-3],![0,4,1,-2],![0,4,3,-2],![0,4,3,-1],![0,5,2,-3],![0,5,2,-2],![0,5,3,-2],![0,6,3,-2],![0,6,3,-1],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,-1,0],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,0],![1,1,-1,0],![1,1,1,-2],![1,1,1,-1],![1,2,-1,0],![1,2,2,-1],![2,-4,-1,-2],![2,-4,-1,1],![2,-3,-5,-1],![2,-3,-1,-2],![2,-3,0,-1],![2,-2,-5,-3],![2,-2,-5,-2],![2,-2,-3,-3],![2,-2,-3,-1],![2,-2,-3,0],![2,-2,-3,1],![2,-2,-3,2],![2,-2,-1,-2],![2,-2,-1,1],![2,-2,1,-3],![2,-2,1,-1],![2,-2,1,2],![2,-2,1,3],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,3],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,0],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,2,1],![2,0,-3,-2],![2,0,-3,0],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,-1,3],![2,0,0,-1],![2,0,1,-3],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-2,3],![2,1,-1,-3],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,1],![2,1,-1,2],![2,1,0,-3],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-3],![2,1,2,-1],![2,1,3,-3],![2,1,3,-2],![2,1,3,-1],![2,2,-1,-2],![2,2,-1,0],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,1,-3],![2,3,1,-2],![2,3,2,-3],![2,4,1,-3],![2,4,1,-2],![2,4,3,-2],![2,4,3,-1],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,1,-2],![3,2,-1,0],![3,2,2,-1],![4,-2,1,2],![4,-1,-4,-3],![4,-1,-4,-1],![4,-1,-3,-3],![4,-1,-3,-2],![4,-1,-3,-1],![4,-1,-3,0],![4,-1,-3,1],![4,-1,-3,2],![4,-1,-3,3],![4,-1,1,-1],![4,-1,1,2],![4,-1,2,-3],![4,-1,2,-1],![4,-1,2,0],![4,-1,2,1],![4,-1,2,2],![4,-1,2,3],![4,0,-3,-2],![4,0,-2,-3],![4,0,-1,-2],![4,0,-1,1],![4,0,1,-1],![4,1,-2,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,2],![4,1,1,-2],![4,1,1,-1],![4,1,2,-3],![4,1,2,-1],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,1],![4,2,-1,3],![4,2,0,-3],![4,2,1,-2],![4,2,1,-1],![4,2,2,-3],![4,2,2,-1],![4,2,3,-2],![4,2,3,-1],![4,3,1,-3],![4,3,1,-2],![4,3,2,-3],![4,4,1,-1],![4,5,2,-3],![4,5,2,-2],![4,5,3,-2],![5,2,-1,0],![5,2,2,-1],![6,0,-3,2],![6,0,3,-2],![6,1,-2,-3],![6,1,-2,-2],![6,1,-2,-1],![6,1,-2,0],![6,1,-2,1],![6,1,-2,3],![6,1,-1,-2],![6,1,-1,1],![6,1,3,-3],![6,1,3,-2],![6,1,3,-1],![6,2,-1,-3],![6,2,-1,-2],![6,2,-1,1],![6,2,-1,3],![6,2,1,-1],![6,2,3,-2],![6,2,3,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-3],![6,3,1,-2],![6,3,2,-3],![6,3,3,-2],![6,3,3,-1],![6,4,1,-3],![6,4,1,-2],![6,4,3,-2],![6,4,3,-1],![6,5,2,-3],![6,5,2,-2],![6,5,3,-2],![6,6,3,-2],![6,6,3,-1],![8,2,-1,-2],![8,4,1,-3],![8,4,1,-2],![8,4,3,-2],![8,4,3,-1],![10,4,1,-1],![10,5,2,-3],![10,5,2,-2],![10,5,3,-2],![12,6,3,-2],![12,6,3,-1]]

def wires : List Source := [
.positive,.negative,.multiple 55 (-1),.negative,.positive,.multiple 80 1,.positive,.multiple 79 1,.positive,.multiple 155 1,.multiple 224 (-1),.negative,
.multiple 170 (-1),.negative,.multiple 82 (-1),.multiple 82 (-1),.multiple 32 (-1),.multiple 16 (-1),.multiple 17 (-1),.multiple 17 (-1),.multiple 111 1,.positive,.multiple 76 (-1),.negative,
.positive,.positive,.multiple 109 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 144 1,
.multiple 201 (-1),.negative,.multiple 168 (-1),.negative,.multiple 67 1,.multiple 67 1,.multiple 112 1,.positive,.multiple 165 (-1),.negative,.multiple 108 (-1),.negative,
.multiple 63 (-1),.negative,.positive,.positive,.multiple 53 (-1),.negative,.positive,.negative,.multiple 107 (-1),.negative,.positive,.positive,
.multiple 52 (-1),.negative,.positive,.positive,.multiple 110 (-1),.negative,.positive,.negative,.positive,.multiple 80 1,.positive,.multiple 79 1,
.positive,.multiple 155 1,.multiple 213 (-1),.negative,.multiple 170 (-1),.negative,.multiple 56 1,.positive,.multiple 66 1,.positive,.multiple 111 1,.positive,
.multiple 166 (-1),.negative,.multiple 76 (-1),.negative,.multiple 109 (-1),.negative,.multiple 64 (-1),.negative,.multiple 54 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 75 1,.positive,.multiple 74 1,.positive,.multiple 144 1,.multiple 168 (-1),.negative,.multiple 112 1,.positive,
.positive,.positive,.positive,.positive,.multiple 53 (-1),.negative,.positive,.multiple 62 1,.multiple 107 (-1),.negative,.multiple 52 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 68 1,.multiple 65 1,.multiple 58 1,.multiple 55 1,.multiple 114 1,.multiple 110 1,.multiple 223 (-1),.negative,
.multiple 164 (-1),.negative,.multiple 57 (-1),.multiple 57 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 73 (-1),.negative,
.positive,.positive,.multiple 152 (-1),.negative,.positive,.negative,.multiple 11 (-1),.negative,.multiple 25 (-1),.negative,.multiple 116 1,.multiple 104 1,
.multiple 195 (-1),.negative,.multiple 163 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 167 (-1),.negative,.multiple 134 (-1),.negative,
.multiple 72 (-1),.negative,.positive,.positive,.multiple 77 (-1),.negative,.multiple 5 (-1),.negative,.multiple 122 (-1),.negative,.positive,.positive,
.multiple 71 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 68 1,.multiple 65 1,.multiple 58 1,.multiple 55 1,
.multiple 114 1,.multiple 110 1,.multiple 199 (-1),.negative,.multiple 164 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 169 (-1),.negative,.multiple 73 (-1),.negative,.multiple 152 (-1),.negative,.multiple 78 (-1),.negative,.multiple 81 (-1),.negative,.multiple 11 (-1),.negative,
.multiple 25 (-1),.negative,.multiple 69 1,.multiple 61 1,.multiple 59 1,.multiple 51 1,.multiple 116 1,.multiple 104 1,.multiple 163 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 77 (-1),.negative,.multiple 70 1,.multiple 60 1,.multiple 122 (-1),.negative,.multiple 71 (-1),.negative,
.positive,.multiple 17 1,.multiple 5 (-1),.multiple 31 1,.positive,.multiple 32 1,.positive,.multiple 40 1,.positive,.multiple 41 1,.multiple 50 (-1),.negative,
.multiple 45 (-1),.negative,.multiple 34 (-1),.multiple 34 (-1),.multiple 22 (-1),.multiple 33 (-1),.multiple 19 (-1),.multiple 19 (-1),.multiple 6 1,.multiple 18 (-1),.multiple 30 (-1),.negative,
.multiple 26 1,.multiple 0 (-1),.multiple 36 (-1),.multiple 14 1,.multiple 15 (-1),.multiple 15 1,.multiple 10 (-1),.multiple 29 1,.multiple 4 (-1),.multiple 39 1,.positive,.multiple 44 1,
.multiple 49 (-1),.negative,.multiple 48 (-1),.negative,.multiple 21 (-1),.multiple 21 (-1),.multiple 1 (-1),.multiple 20 (-1),.multiple 47 (-1),.negative,.multiple 43 (-1),.multiple 8 1,
.multiple 38 (-1),.multiple 9 1,.multiple 13 1,.multiple 13 1,.multiple 35 (-1),.multiple 28 1,.multiple 24 (-1),.multiple 37 1,.multiple 46 (-1),.multiple 2 1,.multiple 7 1,.multiple 7 1,
.multiple 42 (-1),.multiple 23 1,.multiple 27 1,.multiple 27 1,.multiple 125 (-1),.multiple 17 1,.multiple 230 (-1),.multiple 31 1,.multiple 104 (-1),.multiple 32 1,.multiple 177 (-1),.multiple 40 1,
.multiple 92 (-1),.multiple 41 1,.multiple 260 (-1),.multiple 90 1,.multiple 162 (-1),.multiple 91 1,.multiple 93 1,.multiple 93 1,.multiple 178 1,.multiple 94 1,.multiple 105 1,.multiple 105 1,
.multiple 231 1,.multiple 106 1,.multiple 154 (-1),.multiple 124 1,.multiple 240 1,.multiple 127 1,.multiple 246 (-1),.multiple 142 1,.multiple 143 (-1),.multiple 143 1,.multiple 198 (-1),.multiple 153 1,
.multiple 229 (-1),.multiple 158 1,.multiple 176 (-1),.multiple 161 1,.multiple 259 (-1),.multiple 174 1,.multiple 222 (-1),.multiple 175 1,.multiple 179 1,.multiple 179 1,.multiple 225 1,.multiple 180 1,
.multiple 257 (-1),.multiple 190 1,.multiple 253 (-1),.multiple 196 1,.multiple 217 (-1),.multiple 197 1,.multiple 200 1,.multiple 200 1,.multiple 245 (-1),.multiple 209 1,.multiple 239 (-1),.multiple 216 1,
.multiple 256 (-1),.multiple 227 1,.multiple 232 1,.multiple 232 1,.multiple 252 (-1),.multiple 238 1,.multiple 241 1,.multiple 241 1,.positive,.multiple 145 1,.multiple 185 1,.multiple 212 1,
.positive,.multiple 213 1,.positive,.multiple 250 1,.positive,.multiple 251 1,.multiple 260 (-1),.negative,.multiple 255 (-1),.negative,.multiple 244 (-1),.multiple 244 (-1),
.multiple 237 (-1),.multiple 243 (-1),.multiple 204 (-1),.multiple 204 (-1),.multiple 184 (-1),.multiple 203 (-1),.multiple 154 (-1),.negative,.multiple 98 (-1),.multiple 129 (-1),.multiple 36 (-1),.multiple 14 1,
.multiple 15 (-1),.multiple 15 1,.multiple 117 1,.multiple 153 1,.multiple 186 1,.multiple 218 1,.positive,.multiple 254 1,.multiple 259 (-1),.negative,.multiple 258 (-1),.negative,
.multiple 236 (-1),.multiple 236 (-1),.multiple 226 (-1),.multiple 235 (-1),.multiple 221 (-1),.negative,.multiple 160 (-1),.multiple 119 (-1),.multiple 157 (-1),.multiple 118 (-1),.multiple 115 (-1),.multiple 115 (-1),
.multiple 35 (-1),.multiple 28 1,.multiple 99 1,.multiple 156 1,.multiple 220 (-1),.multiple 188 (-1),.multiple 183 (-1),.multiple 183 (-1),.multiple 159 (-1),.multiple 100 (-1),.multiple 97 (-1),.multiple 97 (-1),
.positive,.multiple 145 1,.multiple 134 (-1),.multiple 212 1,.positive,.multiple 213 1,.positive,.multiple 250 1,.positive,.multiple 251 1,.multiple 271 (-1),.negative,
.multiple 265 (-1),.negative,.multiple 215 (-1),.multiple 215 (-1),.multiple 150 (-1),.multiple 214 (-1),.multiple 147 (-1),.multiple 147 (-1),.multiple 135 1,.multiple 146 (-1),.multiple 211 (-1),.negative,
.multiple 207 1,.multiple 0 (-1),.multiple 246 (-1),.multiple 142 1,.multiple 143 (-1),.multiple 143 1,.multiple 139 (-1),.multiple 210 1,.multiple 133 (-1),.multiple 249 1,.positive,.multiple 264 1,
.multiple 270 (-1),.negative,.multiple 269 (-1),.negative,.multiple 149 (-1),.multiple 149 (-1),.multiple 1 (-1),.multiple 148 (-1),.multiple 268 (-1),.negative,.multiple 263 (-1),.multiple 137 1,
.multiple 248 (-1),.multiple 138 1,.multiple 141 1,.multiple 141 1,.multiple 245 (-1),.multiple 209 1,.multiple 206 (-1),.multiple 247 1,.multiple 267 (-1),.multiple 131 1,.multiple 136 1,.multiple 136 1,
.multiple 262 (-1),.multiple 205 1,.multiple 208 1,.multiple 208 1,.positive,.negative,.multiple 5 (-1),.negative,.positive,.negative,.positive,.negative,
.positive,.multiple 111 (-1),.multiple 84 1,.negative,.multiple 96 1,.negative,.multiple 126 1,.multiple 126 1,.multiple 140 1,.positive,.positive,.positive,
.positive,.positive,.positive,.negative,.positive,.positive,.multiple 120 1,.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.negative,.multiple 171 1,.negative,.multiple 182 1,.negative,.positive,.positive,.positive,.positive,
.multiple 187 1,.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.multiple 125 (-1),.negative,.multiple 230 (-1),.negative,
.multiple 104 (-1),.negative,.multiple 177 (-1),.negative,.multiple 92 (-1),.multiple 111 (-1),.multiple 219 (-1),.negative,.multiple 30 (-1),.negative,.multiple 192 1,.multiple 192 1,
.multiple 234 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.positive,.positive,.multiple 194 (-1),.negative,
.positive,.negative,.multiple 103 (-1),.negative,.multiple 173 (-1),.negative,.multiple 85 (-1),.negative,.multiple 151 (-1),.negative,.multiple 9 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 132 (-1),.negative,.multiple 121 (-1),.negative,.positive,.negative,.positive,.positive,
.multiple 101 (-1),.negative,.multiple 89 (-1),.negative,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.positive,.negative,.multiple 185 1,.negative,.positive,.multiple 128 1,.positive,.multiple 108 1,.positive,.multiple 202 1,.multiple 219 (-1),.negative,
.multiple 211 (-1),.negative,.multiple 193 (-1),.multiple 193 (-1),.multiple 181 (-1),.multiple 95 (-1),.multiple 113 (-1),.multiple 113 (-1),.multiple 87 (-1),.positive,.positive,.negative,
.positive,.positive,.multiple 120 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 123 1,
.multiple 151 (-1),.negative,.multiple 138 (-1),.negative,.multiple 86 (-1),.multiple 86 (-1),.multiple 83 (-1),.positive,.multiple 3 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.negative,.multiple 134 (-1),.negative,.positive,.multiple 128 1,.positive,.multiple 108 1,
.positive,.multiple 202 1,.multiple 266 (-1),.negative,.multiple 242 (-1),.negative,.multiple 130 (-1),.multiple 130 (-1),.multiple 12 1,.positive,.positive,.positive,
.positive,.positive,.multiple 124 (-1),.negative,.positive,.positive,.multiple 194 (-1),.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 191 1,.multiple 261 (-1),.negative,.multiple 233 (-1),.negative,.positive,.positive,.positive,.positive,
.multiple 228 (-1),.negative,.multiple 189 (-1),.negative,.multiple 102 (-1),.negative,.positive,.positive,.multiple 101 (-1),.negative,.positive,.negative,
.multiple 172 (-1),.negative,.positive,.positive,.multiple 88 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_22_0.linear,Pascal199Case_22_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 22) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_22_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_22_0
