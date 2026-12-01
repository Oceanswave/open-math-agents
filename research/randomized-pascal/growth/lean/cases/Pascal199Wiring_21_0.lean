import Pascal199Case_21_0

import Pascal199Observable

namespace Pascal199Wiring_21_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-5,-3],![0,1,-3,-3],![0,1,-3,-1],![0,1,-3,1],![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-1],![0,1,2,-2],![0,1,3,-1],![0,2,-4,-3],![0,2,-3,-3],![0,2,-3,-2],![0,2,-3,2],![0,2,-2,-3],![0,2,-2,-1],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,0],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-2],![0,2,3,-2],![0,3,-2,-3],![0,3,-2,-2],![0,3,-2,3],![0,3,-1,-3],![0,3,-1,3],![0,3,0,-2],![0,3,0,-1],![0,3,1,-3],![0,3,1,-2],![0,3,2,-3],![0,3,2,-2],![0,3,2,-1],![0,3,3,-2],![0,3,4,-2],![0,3,5,-1],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,0],![2,-1,-5,-3],![2,-1,-5,1],![2,-1,-3,-1],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,2],![2,-1,-2,3],![2,-1,-1,0],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,-1,3,-2],![2,-1,4,-2],![2,-1,4,3],![2,0,-3,-2],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,-2],![2,0,-1,2],![2,0,0,-1],![2,0,1,-2],![2,1,-5,-3],![2,1,-3,-3],![2,1,-3,-1],![2,1,-3,1],![2,1,-2,-3],![2,1,-2,0],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-1],![2,1,2,-2],![2,1,3,-1],![2,2,-2,1],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,-2,-3],![2,3,-2,2],![2,3,-1,1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,4,-2,-3],![2,4,-1,-2],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![2,4,3,-2],![2,5,1,-3],![2,5,2,-2],![2,5,4,-2],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,1,-1,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,2],![4,1,-3,2],![4,1,-2,-1],![4,1,-2,0],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,-1,3],![4,1,0,-2],![4,1,0,-1],![4,1,2,-3],![4,1,2,-2],![4,1,2,-1],![4,1,5,-1],![4,2,-4,-3],![4,2,-3,-3],![4,2,-3,-2],![4,2,-3,2],![4,2,-2,-3],![4,2,-2,-1],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-2],![4,2,3,-2],![4,3,-2,-3],![4,3,-2,2],![4,3,-1,1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-1],![4,3,2,-2],![4,4,-1,-3],![4,4,-1,2],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,0,-3],![4,5,0,-2],![4,5,1,-1],![4,5,3,-1],![4,7,2,-3],![4,7,3,-2],![4,7,5,-1],![5,2,-1,0],![5,5,2,-1],![6,3,-2,-3],![6,3,-2,-2],![6,3,-2,3],![6,3,-1,-3],![6,3,-1,3],![6,3,0,-2],![6,3,0,-1],![6,3,1,-3],![6,3,1,-2],![6,3,2,-3],![6,3,2,-2],![6,3,2,-1],![6,3,3,-2],![6,3,4,-2],![6,3,5,-1],![6,4,-2,-3],![6,4,-1,-2],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,4,3,-2],![6,5,0,-3],![6,5,0,-2],![6,5,1,-1],![6,5,3,-1],![6,6,1,-2],![6,6,2,-1],![6,7,2,-2],![6,7,3,-1],![6,8,3,-2],![6,9,4,-2],![6,9,5,-1],![8,5,1,-3],![8,5,2,-2],![8,5,4,-2],![8,7,2,-2],![8,7,3,-1],![10,7,2,-3],![10,7,3,-2],![10,7,5,-1],![10,8,3,-2],![12,9,4,-2],![12,9,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 67 1,.multiple 66 1,.multiple 62 1,.multiple 60 1,.multiple 130 1,.multiple 129 1,.multiple 212 (-1),.negative,
.multiple 159 (-1),.negative,.multiple 61 (-1),.multiple 61 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 72 (-1),.negative,
.positive,.positive,.multiple 136 (-1),.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.negative,.multiple 131 1,.multiple 128 1,
.multiple 201 (-1),.negative,.multiple 158 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 160 (-1),.negative,.multiple 134 (-1),.negative,
.multiple 71 (-1),.negative,.positive,.positive,.multiple 73 (-1),.negative,.multiple 0 (-1),.negative,.multiple 132 (-1),.negative,.positive,.positive,
.multiple 70 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 67 1,.multiple 66 1,.multiple 62 1,.multiple 60 1,
.multiple 130 1,.multiple 129 1,.multiple 202 (-1),.negative,.multiple 159 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 161 (-1),.negative,.multiple 72 (-1),.negative,.multiple 136 (-1),.negative,.multiple 74 (-1),.negative,.multiple 75 (-1),.negative,.multiple 1 (-1),.negative,
.multiple 2 (-1),.negative,.multiple 68 1,.multiple 65 1,.multiple 63 1,.multiple 59 1,.multiple 131 1,.multiple 128 1,.multiple 158 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 73 (-1),.negative,.multiple 69 1,.multiple 64 1,.multiple 132 (-1),.negative,.multiple 70 (-1),.negative,
.positive,.positive,.multiple 48 (-1),.multiple 62 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 84 1,.multiple 117 1,.negative,.negative,
.multiple 154 1,.multiple 157 1,.multiple 91 (-1),.negative,.positive,.negative,.positive,.multiple 10 (-1),.positive,.multiple 8 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 52 1,.multiple 52 1,.multiple 80 1,.multiple 105 1,.negative,.negative,.multiple 96 (-1),.negative,
.multiple 55 (-1),.negative,.multiple 156 1,.multiple 156 1,.multiple 50 (-1),.negative,.positive,.multiple 26 (-1),.multiple 99 (-1),.negative,.multiple 166 1,.multiple 166 1,
.multiple 51 (-1),.negative,.multiple 211 1,.multiple 211 1,.multiple 88 (-1),.multiple 130 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 47 1,.multiple 57 1,.multiple 53 1,.multiple 58 1,.multiple 84 1,.multiple 117 1,
.negative,.negative,.negative,.negative,.multiple 91 (-1),.negative,.multiple 54 (-1),.negative,.multiple 49 (-1),.multiple 76 (-1),.positive,.multiple 10 (-1),
.positive,.multiple 8 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 80 1,.multiple 105 1,
.multiple 153 1,.multiple 155 1,.multiple 169 1,.multiple 186 1,.multiple 50 (-1),.negative,.positive,.multiple 56 1,.multiple 99 (-1),.negative,.multiple 51 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 10 (-1),.multiple 1 1,.multiple 26 (-1),.multiple 0 1,.multiple 8 (-1),.multiple 2 1,.multiple 46 (-1),.multiple 3 1,
.multiple 17 (-1),.multiple 5 1,.multiple 11 1,.multiple 11 1,.positive,.positive,.positive,.positive,.positive,.positive,.multiple 15 (-1),.multiple 9 1,
.positive,.positive,.multiple 43 (-1),.multiple 7 1,.multiple 14 (-1),.multiple 14 1,.multiple 29 (-1),.multiple 13 1,.multiple 38 (-1),.multiple 12 1,.multiple 23 (-1),.multiple 16 1,
.multiple 45 (-1),.multiple 18 1,.multiple 31 (-1),.multiple 20 1,.positive,.positive,.positive,.positive,.multiple 44 (-1),.multiple 19 1,.multiple 42 (-1),.multiple 22 1,
.multiple 30 (-1),.multiple 25 1,.positive,.positive,.multiple 40 (-1),.multiple 24 1,.multiple 37 (-1),.multiple 28 1,.multiple 41 (-1),.multiple 32 1,.positive,.positive,
.multiple 39 (-1),.multiple 35 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 119 (-1),.multiple 1 1,.multiple 186 (-1),.multiple 0 1,
.multiple 117 (-1),.multiple 2 1,.multiple 227 (-1),.multiple 112 1,.multiple 126 (-1),.multiple 114 1,.multiple 120 1,.multiple 120 1,.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 124 (-1),.multiple 118 1,.positive,.positive,.multiple 224 (-1),.multiple 116 1,.multiple 123 (-1),.multiple 123 1,.multiple 189 (-1),.multiple 122 1,
.multiple 219 (-1),.multiple 121 1,.multiple 183 (-1),.multiple 125 1,.multiple 226 (-1),.multiple 178 1,.multiple 191 (-1),.multiple 180 1,.positive,.positive,.positive,.positive,
.multiple 225 (-1),.multiple 179 1,.multiple 223 (-1),.multiple 182 1,.multiple 190 (-1),.multiple 185 1,.positive,.positive,.multiple 221 (-1),.multiple 184 1,.multiple 218 (-1),.multiple 188 1,
.multiple 222 (-1),.multiple 213 1,.positive,.positive,.multiple 220 (-1),.multiple 216 1,.positive,.positive,.positive,.multiple 133 1,.multiple 169 1,.multiple 199 1,
.positive,.multiple 202 1,.positive,.multiple 238 1,.positive,.multiple 239 1,.multiple 244 (-1),.negative,.multiple 241 (-1),.negative,.multiple 236 (-1),.multiple 236 (-1),
.multiple 231 (-1),.multiple 235 (-1),.multiple 196 (-1),.multiple 196 (-1),.multiple 165 (-1),.multiple 192 (-1),.multiple 142 (-1),.negative,.multiple 79 (-1),.multiple 113 (-1),.multiple 43 (-1),.multiple 7 1,
.multiple 14 (-1),.multiple 14 1,.positive,.multiple 140 1,.positive,.multiple 204 1,.positive,.multiple 240 1,.multiple 243 (-1),.negative,.multiple 242 (-1),.negative,
.multiple 229 (-1),.multiple 229 (-1),.multiple 214 (-1),.multiple 228 (-1),.multiple 209 (-1),.negative,.multiple 151 (-1),.negative,.multiple 148 (-1),.negative,.multiple 104 (-1),.multiple 104 (-1),
.multiple 40 (-1),.multiple 24 1,.multiple 93 1,.multiple 146 1,.multiple 208 (-1),.negative,.multiple 162 (-1),.multiple 162 (-1),.multiple 150 (-1),.multiple 97 (-1),.multiple 77 (-1),.multiple 77 (-1),
.positive,.multiple 133 1,.multiple 96 (-1),.multiple 199 1,.positive,.multiple 202 1,.positive,.multiple 238 1,.positive,.multiple 239 1,.multiple 255 (-1),.negative,
.multiple 249 (-1),.negative,.multiple 206 (-1),.multiple 206 (-1),.multiple 147 (-1),.multiple 205 (-1),.multiple 141 (-1),.multiple 141 (-1),.multiple 100 1,.multiple 137 (-1),.multiple 197 (-1),.negative,
.positive,.multiple 4 (-1),.multiple 224 (-1),.multiple 116 1,.multiple 123 (-1),.multiple 123 1,.multiple 110 (-1),.multiple 195 1,.multiple 90 (-1),.multiple 234 1,.positive,.multiple 248 1,
.multiple 254 (-1),.negative,.multiple 253 (-1),.negative,.multiple 145 (-1),.multiple 145 (-1),.multiple 33 (-1),.multiple 144 (-1),.multiple 251 (-1),.negative,.multiple 246 (-1),.multiple 106 1,
.multiple 232 (-1),.multiple 108 1,.positive,.positive,.multiple 221 (-1),.multiple 184 1,.multiple 172 (-1),.multiple 230 1,.multiple 250 (-1),.multiple 81 1,.multiple 103 1,.multiple 103 1,
.multiple 245 (-1),.multiple 168 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 10 (-1),.multiple 131 (-1),.multiple 26 (-1),.multiple 200 (-1),
.multiple 8 (-1),.multiple 127 (-1),.multiple 78 1,.negative,.multiple 115 1,.negative,.multiple 139 1,.multiple 139 1,.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 120 1,.negative,.positive,.positive,.multiple 85 1,.negative,.positive,.negative,.positive,.negative,
.multiple 92 1,.negative,.positive,.multiple 193 (-1),.multiple 163 1,.negative,.multiple 181 1,.negative,.positive,.positive,.positive,.positive,
.multiple 164 1,.negative,.multiple 167 1,.negative,.multiple 187 1,.negative,.positive,.positive,.multiple 170 1,.negative,.positive,.negative,
.multiple 215 1,.negative,.positive,.positive,.multiple 217 1,.negative,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 119 (-1),.multiple 131 (-1),.multiple 186 (-1),.multiple 200 (-1),.multiple 117 (-1),.multiple 127 (-1),.multiple 177 (-1),.negative,.multiple 6 1,.negative,.multiple 194 1,.multiple 194 1,
.positive,.positive,.positive,.positive,.positive,.positive,.multiple 11 1,.negative,.positive,.positive,.multiple 176 (-1),.negative,
.positive,.negative,.multiple 110 (-1),.negative,.multiple 173 (-1),.negative,.multiple 107 (-1),.multiple 138 (-1),.multiple 102 (-1),.negative,.multiple 21 1,.negative,
.positive,.positive,.positive,.positive,.multiple 101 (-1),.negative,.multiple 98 (-1),.negative,.multiple 27 1,.negative,.positive,.positive,
.multiple 95 (-1),.negative,.multiple 89 (-1),.negative,.multiple 34 1,.negative,.positive,.positive,.multiple 36 1,.negative,.positive,.positive,
.positive,.negative,.multiple 169 1,.negative,.positive,.multiple 135 1,.positive,.multiple 134 1,.positive,.multiple 203 1,.multiple 210 (-1),.negative,
.multiple 207 (-1),.negative,.multiple 197 (-1),.multiple 197 (-1),.multiple 189 (-1),.multiple 122 (-1),.multiple 123 (-1),.multiple 123 (-1),.multiple 83 (-1),.positive,.multiple 15 (-1),.negative,
.positive,.positive,.multiple 85 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 143 1,
.multiple 152 (-1),.negative,.multiple 149 (-1),.negative,.multiple 108 (-1),.multiple 108 (-1),.multiple 82 (-1),.positive,.multiple 44 (-1),.negative,.multiple 86 1,.negative,
.multiple 109 1,.negative,.positive,.positive,.multiple 170 1,.negative,.positive,.negative,.multiple 87 1,.negative,.positive,.positive,
.multiple 171 1,.negative,.positive,.positive,.positive,.negative,.multiple 96 (-1),.negative,.positive,.multiple 135 1,.positive,.multiple 134 1,
.positive,.multiple 203 1,.multiple 252 (-1),.negative,.multiple 237 (-1),.negative,.multiple 142 (-1),.multiple 142 (-1),.multiple 29 (-1),.multiple 13 (-1),.multiple 14 (-1),.multiple 14 (-1),
.positive,.positive,.multiple 124 (-1),.negative,.positive,.positive,.multiple 176 (-1),.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 198 1,.multiple 247 (-1),.negative,.multiple 233 (-1),.negative,.positive,.positive,.positive,.positive,
.multiple 225 (-1),.negative,.multiple 175 (-1),.negative,.multiple 111 (-1),.negative,.positive,.positive,.multiple 95 (-1),.negative,.positive,.negative,
.multiple 174 (-1),.negative,.positive,.positive,.multiple 94 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_21_0.linear,Pascal199Case_21_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 21) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_21_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_21_0
