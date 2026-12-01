import Pascal199Case_12_0

import Pascal199Observable

namespace Pascal199Wiring_12_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-5,-3],![0,1,-4,-3],![0,1,-4,-2],![0,1,-3,-1],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-2,1],![0,1,-1,-3],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-1],![0,2,-3,-3],![0,2,-3,-2],![0,2,-2,-1],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,-1],![0,2,-1,0],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-2],![0,3,-2,-3],![0,3,-2,-2],![0,3,-1,-3],![0,3,-1,-1],![0,3,0,-2],![0,3,1,-2],![0,3,2,-1],![0,4,-1,-2],![0,4,0,-3],![0,4,0,-1],![0,4,1,-2],![0,5,0,-3],![0,5,0,-2],![0,5,1,-2],![0,6,1,-2],![0,6,2,-1],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,-2],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,0,0],![1,-1,1,0],![1,-1,1,1],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,0,-2,0],![1,0,-1,-1],![1,0,-1,0],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,-1],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-4,-5,-2],![2,-4,-2,1],![2,-3,-4,-2],![2,-3,-4,-1],![2,-3,1,-1],![2,-2,-6,-3],![2,-2,-4,-1],![2,-2,-3,-2],![2,-2,-2,-3],![2,-2,-1,2],![2,-2,0,-3],![2,-2,0,-1],![2,-2,0,1],![2,-2,0,3],![2,-2,1,-2],![2,-2,1,0],![2,-2,2,1],![2,-2,3,2],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,0],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,0],![2,-1,1,1],![2,-1,1,3],![2,-1,2,1],![2,-1,2,2],![2,-1,4,3],![2,0,-4,-3],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,2],![2,0,0,-1],![2,0,1,-2],![2,1,-5,-3],![2,1,-4,-3],![2,1,-4,-2],![2,1,-3,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-3],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-1],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,0,-1],![2,2,1,-2],![2,3,-2,-3],![2,3,-1,-3],![2,3,-1,1],![2,3,0,-2],![2,4,-1,-2],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![3,0,-2,-2],![3,0,-2,0],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,-2],![3,1,-2,0],![3,2,-1,-1],![3,2,-1,0],![4,-2,-1,2],![4,-1,-6,-3],![4,-1,-4,-1],![4,-1,-3,-1],![4,-1,-3,0],![4,-1,-2,1],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,-1],![4,-1,2,-1],![4,-1,2,0],![4,-1,3,1],![4,-1,4,2],![4,-1,5,3],![4,0,-2,-1],![4,0,-1,-3],![4,0,-1,-2],![4,0,-1,2],![4,0,1,-2],![4,1,-4,-3],![4,1,-2,-2],![4,1,-2,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,1],![4,1,-1,2],![4,1,0,-2],![4,1,1,-1],![4,1,2,-1],![4,2,-3,-3],![4,2,-3,-2],![4,2,-2,-1],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-2],![4,3,-2,-3],![4,3,-1,-3],![4,3,-1,1],![4,3,0,-2],![4,4,2,-1],![4,5,0,-3],![4,5,0,-2],![4,5,1,-2],![5,2,-1,-1],![5,2,-1,0],![6,0,-5,-2],![6,1,-5,-3],![6,1,-4,-2],![6,1,-3,-1],![6,1,-2,0],![6,1,-2,1],![6,1,-1,1],![6,1,0,-3],![6,1,0,-2],![6,1,1,-2],![6,1,2,-1],![6,2,-3,-2],![6,2,-2,-1],![6,2,-1,0],![6,2,-1,2],![6,2,0,-3],![6,2,0,-1],![6,2,1,-2],![6,3,-2,-3],![6,3,-2,-2],![6,3,-1,-3],![6,3,-1,-1],![6,3,0,-2],![6,3,1,-2],![6,3,2,-1],![6,4,-1,-2],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,5,0,-3],![6,5,0,-2],![6,5,1,-2],![6,6,1,-2],![6,6,2,-1],![8,2,1,-2],![8,3,-1,1],![8,4,-1,-2],![8,4,0,-3],![8,4,0,-1],![8,4,1,-2],![10,4,2,-1],![10,5,0,-3],![10,5,0,-2],![10,5,1,-2],![12,6,1,-2],![12,6,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 61 1,.multiple 60 1,.multiple 52 1,.multiple 49 1,.multiple 106 1,.multiple 103 1,.multiple 220 (-1),.negative,
.multiple 160 (-1),.negative,.multiple 51 (-1),.multiple 51 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 71 (-1),.negative,
.positive,.positive,.multiple 146 (-1),.negative,.positive,.negative,.multiple 11 (-1),.negative,.multiple 25 (-1),.negative,.multiple 110 1,.multiple 100 1,
.multiple 191 (-1),.negative,.multiple 158 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 162 (-1),.negative,.multiple 132 (-1),.negative,
.multiple 69 (-1),.negative,.positive,.positive,.multiple 73 (-1),.negative,.multiple 7 (-1),.negative,.multiple 117 (-1),.negative,.positive,.positive,
.multiple 67 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 61 1,.multiple 60 1,.multiple 52 1,.multiple 49 1,
.multiple 106 1,.multiple 103 1,.multiple 194 (-1),.negative,.multiple 160 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 164 (-1),.negative,.multiple 71 (-1),.negative,.multiple 146 (-1),.negative,.multiple 75 (-1),.negative,.multiple 77 (-1),.negative,.multiple 11 (-1),.negative,
.multiple 25 (-1),.negative,.multiple 62 1,.multiple 58 1,.multiple 53 1,.multiple 47 1,.multiple 110 1,.multiple 100 1,.multiple 158 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 73 (-1),.negative,.multiple 64 1,.multiple 56 1,.multiple 117 (-1),.negative,.multiple 67 (-1),.negative,
.negative,.positive,.negative,.multiple 52 (-1),.multiple 74 1,.positive,.multiple 72 1,.positive,.multiple 145 1,.positive,.negative,.multiple 219 (-1),
.negative,.multiple 163 (-1),.multiple 76 (-1),.multiple 76 (-1),.multiple 5 (-1),.multiple 24 (-1),.multiple 10 (-1),.multiple 10 (-1),.positive,.multiple 111 1,.negative,.multiple 70 (-1),
.positive,.positive,.negative,.multiple 102 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.multiple 130 1,.positive,
.negative,.multiple 189 (-1),.negative,.multiple 161 (-1),.multiple 65 1,.multiple 65 1,.positive,.multiple 114 1,.negative,.multiple 157 (-1),.negative,.multiple 98 (-1),
.negative,.multiple 57 (-1),.positive,.positive,.negative,.multiple 48 (-1),.negative,.positive,.negative,.multiple 97 (-1),.positive,.positive,
.negative,.multiple 46 (-1),.positive,.positive,.negative,.multiple 106 (-1),.negative,.positive,.multiple 74 1,.positive,.multiple 72 1,.positive,
.multiple 145 1,.positive,.negative,.multiple 205 (-1),.negative,.multiple 163 (-1),.positive,.multiple 54 1,.positive,.multiple 63 1,.positive,.multiple 111 1,
.negative,.multiple 159 (-1),.negative,.multiple 70 (-1),.negative,.multiple 102 (-1),.negative,.multiple 59 (-1),.negative,.multiple 50 (-1),.negative,.positive,
.negative,.positive,.multiple 68 1,.positive,.multiple 66 1,.positive,.multiple 130 1,.positive,.negative,.multiple 161 (-1),.positive,.multiple 114 1,
.positive,.positive,.positive,.positive,.negative,.multiple 48 (-1),.multiple 55 1,.positive,.negative,.multiple 97 (-1),.negative,.multiple 46 (-1),
.multiple 10 1,.negative,.multiple 19 1,.negative,.multiple 24 1,.multiple 11 1,.multiple 31 1,.multiple 7 1,.multiple 33 1,.multiple 25 1,.negative,.multiple 45 (-1),
.negative,.multiple 39 (-1),.multiple 21 (-1),.multiple 21 (-1),.multiple 20 (-1),.multiple 3 (-1),.multiple 6 (-1),.multiple 6 (-1),.multiple 1 (-1),.positive,.negative,.multiple 28 (-1),
.positive,.positive,.multiple 4 1,.multiple 36 (-1),.multiple 15 1,.multiple 15 (-1),.multiple 23 1,.multiple 17 (-1),.multiple 30 1,.multiple 18 (-1),.multiple 37 1,.multiple 12 1,
.negative,.multiple 44 (-1),.negative,.multiple 42 (-1),.multiple 2 (-1),.multiple 2 (-1),.multiple 0 (-1),.positive,.negative,.multiple 43 (-1),.multiple 9 1,.multiple 40 (-1),
.multiple 14 1,.multiple 34 (-1),.positive,.positive,.multiple 22 1,.multiple 35 (-1),.multiple 32 1,.multiple 29 (-1),.multiple 13 1,.multiple 41 (-1),.positive,.positive,
.multiple 27 1,.multiple 38 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.negative,.multiple 11 1,.negative,.multiple 7 1,
.multiple 111 (-1),.multiple 25 1,.negative,.multiple 79 1,.negative,.multiple 90 1,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.positive,.positive,.negative,.multiple 101 1,.negative,.positive,.negative,.multiple 137 1,
.negative,.multiple 133 1,.negative,.multiple 151 1,.negative,.multiple 165 1,.negative,.multiple 175 1,.positive,.positive,.positive,.positive,
.negative,.multiple 172 1,.negative,.multiple 186 1,.negative,.positive,.positive,.positive,.negative,.multiple 196 1,.negative,.multiple 207 1,
.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.multiple 135 1,.multiple 121 1,.multiple 200 1,.multiple 169 1,
.multiple 205 1,.multiple 194 1,.multiple 240 1,.multiple 225 1,.multiple 242 1,.multiple 234 1,.negative,.multiple 254 (-1),.negative,.multiple 248 (-1),.multiple 233 (-1),.multiple 233 (-1),
.multiple 232 (-1),.multiple 224 (-1),.multiple 190 (-1),.multiple 190 (-1),.multiple 188 (-1),.multiple 167 (-1),.negative,.multiple 147 (-1),.multiple 116 (-1),.multiple 84 (-1),.multiple 4 1,.multiple 36 (-1),
.multiple 15 1,.multiple 15 (-1),.multiple 144 1,.multiple 104 1,.multiple 211 1,.multiple 170 1,.multiple 246 1,.multiple 227 1,.negative,.multiple 253 (-1),.negative,.multiple 251 (-1),
.multiple 223 (-1),.multiple 223 (-1),.multiple 222 (-1),.multiple 221 (-1),.negative,.multiple 218 (-1),.multiple 112 (-1),.multiple 156 (-1),.multiple 107 (-1),.multiple 152 (-1),.multiple 96 (-1),.multiple 96 (-1),
.multiple 22 1,.multiple 35 (-1),.multiple 150 1,.multiple 87 1,.multiple 176 (-1),.multiple 216 (-1),.multiple 166 (-1),.multiple 166 (-1),.multiple 91 (-1),.multiple 154 (-1),.multiple 83 (-1),.multiple 83 (-1),
.negative,.multiple 121 1,.negative,.multiple 169 1,.multiple 120 1,.multiple 194 1,.multiple 98 1,.multiple 225 1,.multiple 193 1,.multiple 234 1,.negative,.multiple 215 (-1),
.negative,.multiple 209 (-1),.multiple 183 (-1),.multiple 183 (-1),.multiple 85 (-1),.multiple 168 (-1),.multiple 99 (-1),.multiple 99 (-1),.positive,.multiple 81 (-1),.negative,.positive,
.positive,.positive,.negative,.multiple 101 1,.negative,.positive,.negative,.multiple 195 1,.negative,.multiple 226 1,.multiple 119 1,.multiple 256 1,
.negative,.multiple 148 (-1),.negative,.multiple 139 (-1),.multiple 80 (-1),.multiple 80 (-1),.positive,.multiple 78 (-1),.negative,.multiple 16 (-1),.negative,.multiple 122 1,
.negative,.positive,.positive,.positive,.negative,.multiple 196 1,.negative,.multiple 235 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.multiple 10 1,.negative,.multiple 19 1,.negative,.multiple 24 1,.multiple 110 (-1),.multiple 31 1,.multiple 179 (-1),
.multiple 33 1,.multiple 93 (-1),.multiple 86 1,.multiple 254 (-1),.multiple 89 1,.multiple 155 (-1),.multiple 94 1,.multiple 94 1,.multiple 95 1,.multiple 180 1,.multiple 113 1,.multiple 113 1,
.multiple 115 1,.positive,.multiple 123 1,.multiple 147 (-1),.positive,.positive,.multiple 129 1,.multiple 245 (-1),.multiple 140 1,.multiple 140 (-1),.multiple 144 1,.multiple 198 (-1),
.multiple 149 1,.multiple 231 (-1),.multiple 153 1,.multiple 177 (-1),.multiple 171 1,.multiple 253 (-1),.multiple 174 1,.multiple 217 (-1),.multiple 181 1,.multiple 181 1,.multiple 182 1,.positive,
.multiple 184 1,.multiple 252 (-1),.multiple 192 1,.multiple 249 (-1),.multiple 197 1,.multiple 214 (-1),.positive,.positive,.multiple 203 1,.multiple 244 (-1),.multiple 212 1,.multiple 238 (-1),
.multiple 228 1,.multiple 250 (-1),.positive,.positive,.multiple 236 1,.multiple 247 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.multiple 110 (-1),.negative,.multiple 179 (-1),.multiple 111 (-1),.multiple 93 (-1),.negative,.multiple 215 (-1),.negative,.multiple 28 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.negative,.multiple 199 (-1),
.negative,.positive,.negative,.multiple 109 (-1),.negative,.multiple 178 (-1),.negative,.multiple 82 (-1),.negative,.multiple 148 (-1),.negative,.multiple 14 (-1),
.positive,.positive,.positive,.positive,.negative,.multiple 141 (-1),.negative,.multiple 124 (-1),.negative,.positive,.positive,.positive,
.negative,.multiple 108 (-1),.negative,.multiple 92 (-1),.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,
.multiple 135 1,.negative,.multiple 200 1,.negative,.multiple 205 1,.multiple 136 1,.multiple 240 1,.multiple 132 1,.multiple 242 1,.multiple 206 1,.negative,.multiple 266 (-1),
.negative,.multiple 259 (-1),.multiple 202 (-1),.multiple 202 (-1),.multiple 201 (-1),.multiple 128 (-1),.multiple 131 (-1),.multiple 131 (-1),.multiple 126 (-1),.positive,.negative,.multiple 209 (-1),
.positive,.positive,.multiple 129 1,.multiple 245 (-1),.multiple 140 1,.multiple 140 (-1),.multiple 204 1,.multiple 142 (-1),.multiple 239 1,.multiple 143 (-1),.multiple 257 1,.multiple 137 1,
.negative,.multiple 265 (-1),.negative,.multiple 263 (-1),.multiple 127 (-1),.multiple 127 (-1),.multiple 125 (-1),.positive,.negative,.multiple 264 (-1),.multiple 134 1,.multiple 260 (-1),
.multiple 139 1,.multiple 243 (-1),.positive,.positive,.multiple 203 1,.multiple 244 (-1),.multiple 241 1,.multiple 210 (-1),.multiple 138 1,.multiple 262 (-1),.positive,.positive,
.multiple 208 1,.multiple 258 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 120 1,.multiple 136 1,.multiple 98 1,.multiple 132 1,
.multiple 193 1,.multiple 206 1,.negative,.multiple 261 (-1),.negative,.multiple 237 (-1),.multiple 118 (-1),.multiple 118 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.multiple 123 (-1),.positive,.positive,.negative,.multiple 199 (-1),.negative,.positive,.negative,.multiple 12 1,
.negative,.multiple 8 1,.multiple 185 1,.multiple 213 1,.negative,.multiple 255 (-1),.negative,.multiple 229 (-1),.positive,.positive,.positive,.positive,
.negative,.multiple 230 (-1),.negative,.multiple 187 (-1),.negative,.multiple 105 (-1),.positive,.positive,.negative,.multiple 108 (-1),.negative,.multiple 26 1,
.negative,.multiple 173 (-1),.positive,.positive,.negative,.multiple 88 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_12_0.linear,Pascal199Case_12_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 12) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_12_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_12_0
