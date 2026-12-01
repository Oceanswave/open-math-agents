import Pascal199Case_19_0

import Pascal199Observable

namespace Pascal199Wiring_19_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-1],![0,0,3,-2],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-2,1],![0,1,-2,2],![0,1,-2,3],![0,1,-1,-2],![0,1,-1,0],![0,1,-1,2],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-2],![0,1,3,-2],![0,1,4,-2],![0,2,-1,-3],![0,2,-1,0],![0,2,-1,2],![0,2,-1,3],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,2,3,-1],![0,2,5,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,4,1,-3],![0,4,3,-1],![0,5,2,-3],![0,5,3,-2],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,0],![1,1,1,-2],![1,1,1,-1],![1,2,-1,0],![1,2,2,-1],![2,-4,-5,-3],![2,-4,-2,-3],![2,-3,-2,-3],![2,-3,-2,2],![2,-3,-1,-2],![2,-2,-5,-3],![2,-2,-5,1],![2,-2,-3,-3],![2,-2,-3,-1],![2,-2,-3,1],![2,-2,-2,1],![2,-2,-1,1],![2,-2,0,-3],![2,-2,0,-1],![2,-2,0,1],![2,-2,0,3],![2,-2,1,-3],![2,-2,1,3],![2,-1,-3,-2],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,0],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,0,-3,-1],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-2,2],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,2],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,3,-2],![2,1,4,-2],![2,2,-1,0],![2,2,0,-1],![2,2,1,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-2],![2,3,2,-2],![2,4,1,-3],![2,4,1,-2],![2,4,3,-1],![2,5,2,-2],![2,6,3,-2],![2,7,4,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-2],![3,2,-1,0],![3,2,2,-1],![4,-2,-4,-3],![4,-1,-4,-3],![4,-1,-4,2],![4,-1,-3,-3],![4,-1,-3,-2],![4,-1,-3,2],![4,-1,-2,-3],![4,-1,-2,2],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,2],![4,-1,2,-3],![4,-1,2,2],![4,-1,2,3],![4,0,-3,2],![4,0,-2,-3],![4,0,-2,-1],![4,0,-1,1],![4,0,1,-1],![4,0,3,-2],![4,1,-2,-1],![4,1,-2,0],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,0],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,-1,3],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,3,-1],![4,2,5,-1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-2],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,5,2,-1],![4,5,3,-2],![4,8,5,-1],![5,2,-1,0],![5,2,2,-1],![6,0,-2,-3],![6,1,-2,-3],![6,1,-2,-2],![6,1,-2,3],![6,1,-1,-2],![6,1,0,-3],![6,1,0,-2],![6,1,1,-2],![6,1,2,-2],![6,1,3,-2],![6,1,4,-2],![6,2,-1,-3],![6,2,-1,3],![6,2,0,-3],![6,2,0,-1],![6,2,1,-1],![6,2,2,-1],![6,2,3,-1],![6,2,5,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,4,1,-3],![6,4,1,-2],![6,4,3,-1],![6,5,2,-3],![6,5,2,-2],![6,5,2,-1],![6,5,3,-2],![6,6,3,-2],![6,7,4,-2],![6,8,5,-1],![8,3,2,-2],![8,4,1,-3],![8,4,3,-1],![8,5,2,-2],![8,7,4,-2],![10,5,2,-3],![10,5,3,-2],![10,6,3,-2],![10,8,5,-1],![12,7,4,-2],![12,8,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 51 1,.multiple 50 1,.multiple 41 1,.multiple 39 1,.multiple 91 1,.multiple 90 1,.multiple 210 (-1),.negative,
.multiple 149 (-1),.negative,.multiple 40 (-1),.multiple 40 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 61 (-1),.negative,
.positive,.positive,.multiple 135 (-1),.negative,.positive,.negative,.multiple 16 (-1),.negative,.multiple 27 (-1),.negative,.multiple 92 1,.multiple 89 1,
.multiple 188 (-1),.negative,.multiple 148 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 152 (-1),.negative,.multiple 127 (-1),.negative,
.multiple 60 (-1),.negative,.positive,.positive,.multiple 63 (-1),.negative,.multiple 15 (-1),.negative,.multiple 112 (-1),.negative,.positive,.positive,
.multiple 59 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 51 1,.multiple 50 1,.multiple 41 1,.multiple 39 1,
.multiple 91 1,.multiple 90 1,.multiple 189 (-1),.negative,.multiple 149 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 154 (-1),.negative,.multiple 61 (-1),.negative,.multiple 135 (-1),.negative,.multiple 64 (-1),.negative,.multiple 66 (-1),.negative,.multiple 16 (-1),.negative,
.multiple 27 (-1),.negative,.multiple 52 1,.multiple 49 1,.multiple 42 1,.multiple 38 1,.multiple 92 1,.multiple 89 1,.multiple 148 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 63 (-1),.negative,.multiple 53 1,.multiple 48 1,.multiple 112 (-1),.negative,.multiple 59 (-1),.negative,
.positive,.positive,.multiple 62 (-1),.multiple 41 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 118 1,.multiple 88 1,.negative,.negative,
.multiple 153 1,.multiple 147 1,.negative,.multiple 95 (-1),.negative,.positive,.multiple 10 (-1),.positive,.multiple 5 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 46 1,.multiple 46 1,.multiple 106 1,.multiple 86 1,.negative,.negative,.negative,.multiple 99 (-1),
.negative,.multiple 55 (-1),.multiple 151 1,.multiple 151 1,.negative,.multiple 44 (-1),.multiple 21 (-1),.positive,.negative,.multiple 103 (-1),.multiple 180 1,.multiple 180 1,
.negative,.multiple 45 (-1),.multiple 209 1,.multiple 209 1,.multiple 132 (-1),.multiple 91 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 57 1,.multiple 37 1,.multiple 58 1,.multiple 47 1,.multiple 118 1,.multiple 88 1,
.negative,.negative,.negative,.negative,.negative,.multiple 95 (-1),.negative,.multiple 54 (-1),.multiple 65 (-1),.multiple 43 (-1),.multiple 10 (-1),.positive,
.multiple 5 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 106 1,.multiple 86 1,
.multiple 150 1,.multiple 146 1,.multiple 191 1,.multiple 184 1,.negative,.multiple 44 (-1),.multiple 56 1,.positive,.negative,.multiple 103 (-1),.negative,.multiple 45 (-1),
.positive,.negative,.multiple 21 1,.negative,.positive,.multiple 16 1,.positive,.multiple 15 1,.positive,.multiple 27 1,.multiple 29 (-1),.negative,
.multiple 28 (-1),.negative,.multiple 26 (-1),.multiple 26 (-1),.multiple 25 (-1),.multiple 13 (-1),.multiple 14 (-1),.multiple 14 (-1),.multiple 4 (-1),.positive,.multiple 0 (-1),.negative,
.positive,.positive,.multiple 6 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 17 1,
.multiple 19 (-1),.negative,.multiple 18 (-1),.negative,.multiple 9 (-1),.multiple 9 (-1),.multiple 3 (-1),.positive,.multiple 1 (-1),.negative,.multiple 7 1,.negative,
.multiple 11 1,.negative,.positive,.positive,.multiple 22 1,.negative,.positive,.negative,.multiple 8 1,.negative,.positive,.positive,
.multiple 23 1,.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 110 (-1),.multiple 16 1,.multiple 184 (-1),.multiple 15 1,
.multiple 88 (-1),.multiple 27 1,.multiple 242 (-1),.multiple 67 1,.multiple 142 (-1),.multiple 75 1,.multiple 111 1,.multiple 111 1,.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 134 (-1),.multiple 109 1,.positive,.positive,.multiple 238 (-1),.multiple 87 1,.multiple 126 (-1),.multiple 126 1,.multiple 195 (-1),.multiple 125 1,
.multiple 231 (-1),.multiple 124 1,.multiple 175 (-1),.multiple 139 1,.multiple 241 (-1),.multiple 155 1,.multiple 207 (-1),.multiple 159 1,.positive,.positive,.positive,.positive,
.multiple 240 (-1),.multiple 158 1,.multiple 237 (-1),.multiple 174 1,.multiple 202 (-1),.multiple 183 1,.positive,.positive,.multiple 234 (-1),.multiple 182 1,.multiple 230 (-1),.multiple 194 1,
.multiple 236 (-1),.multiple 212 1,.positive,.positive,.multiple 233 (-1),.multiple 222 1,.positive,.positive,.positive,.multiple 113 1,.multiple 191 1,.multiple 163 1,
.positive,.multiple 189 1,.positive,.multiple 218 1,.positive,.multiple 227 1,.multiple 229 (-1),.negative,.multiple 228 (-1),.negative,.multiple 226 (-1),.multiple 226 (-1),
.multiple 225 (-1),.multiple 217 (-1),.multiple 187 (-1),.multiple 187 (-1),.multiple 179 (-1),.multiple 161 (-1),.multiple 114 (-1),.negative,.multiple 105 (-1),.multiple 74 (-1),.multiple 6 1,.negative,
.positive,.negative,.positive,.multiple 93 1,.positive,.multiple 165 1,.positive,.multiple 219 1,.multiple 221 (-1),.negative,.multiple 220 (-1),.negative,
.multiple 215 (-1),.multiple 215 (-1),.multiple 213 (-1),.multiple 211 (-1),.multiple 178 (-1),.negative,.multiple 102 (-1),.negative,.multiple 98 (-1),.negative,.multiple 85 (-1),.multiple 85 (-1),
.multiple 22 1,.negative,.positive,.multiple 79 1,.multiple 170 (-1),.negative,.multiple 156 (-1),.multiple 156 (-1),.multiple 83 (-1),.negative,.multiple 72 (-1),.multiple 72 (-1),
.negative,.multiple 113 1,.negative,.multiple 163 1,.positive,.multiple 189 1,.multiple 99 1,.multiple 218 1,.positive,.multiple 227 1,.multiple 253 (-1),.negative,
.multiple 245 (-1),.negative,.multiple 177 (-1),.multiple 177 (-1),.multiple 80 (-1),.multiple 166 (-1),.multiple 94 (-1),.multiple 94 (-1),.positive,.multiple 69 (-1),.multiple 196 (-1),.negative,
.positive,.positive,.multiple 238 (-1),.multiple 87 1,.multiple 126 (-1),.multiple 126 1,.multiple 133 (-1),.multiple 186 1,.multiple 137 (-1),.multiple 216 1,.positive,.multiple 243 1,
.multiple 252 (-1),.negative,.multiple 249 (-1),.negative,.multiple 71 (-1),.multiple 71 (-1),.positive,.multiple 68 (-1),.multiple 250 (-1),.negative,.multiple 246 (-1),.multiple 107 1,
.multiple 232 (-1),.multiple 122 1,.positive,.positive,.multiple 234 (-1),.multiple 182 1,.multiple 200 (-1),.multiple 224 1,.multiple 248 (-1),.multiple 115 1,.positive,.positive,
.multiple 244 (-1),.multiple 190 1,.positive,.positive,.positive,.negative,.multiple 21 1,.negative,.positive,.multiple 92 (-1),.positive,.multiple 164 (-1),
.positive,.multiple 77 (-1),.multiple 73 1,.negative,.multiple 76 1,.negative,.multiple 78 1,.multiple 78 1,.multiple 81 1,.multiple 167 1,.multiple 96 1,.multiple 96 1,
.multiple 104 1,.positive,.multiple 111 1,.negative,.positive,.positive,.multiple 119 1,.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 162 (-1),.multiple 157 1,.negative,.multiple 160 1,.negative,.multiple 169 1,.multiple 169 1,.multiple 171 1,.positive,
.multiple 173 1,.negative,.multiple 181 1,.negative,.multiple 185 1,.negative,.positive,.positive,.multiple 192 1,.negative,.positive,.negative,
.multiple 214 1,.negative,.positive,.positive,.multiple 223 1,.negative,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 110 (-1),.multiple 92 (-1),.multiple 184 (-1),.multiple 164 (-1),.multiple 88 (-1),.multiple 77 (-1),.multiple 208 (-1),.negative,.multiple 34 (-1),.negative,.multiple 176 1,.multiple 176 1,
.positive,.positive,.positive,.positive,.positive,.positive,.multiple 26 (-1),.negative,.positive,.positive,.multiple 206 (-1),.negative,
.multiple 14 (-1),.multiple 14 1,.multiple 133 (-1),.multiple 97 (-1),.multiple 201 (-1),.multiple 168 (-1),.multiple 108 (-1),.multiple 70 (-1),.multiple 145 (-1),.negative,.multiple 36 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 144 (-1),.negative,.multiple 143 (-1),.negative,.multiple 32 (-1),.multiple 9 1,.positive,.positive,
.multiple 141 (-1),.multiple 101 (-1),.multiple 136 (-1),.multiple 82 (-1),.multiple 35 (-1),.multiple 2 1,.positive,.positive,.multiple 33 (-1),.multiple 20 1,.positive,.positive,
.positive,.negative,.multiple 191 1,.negative,.positive,.multiple 128 1,.positive,.multiple 127 1,.positive,.multiple 197 1,.multiple 199 (-1),.negative,
.multiple 198 (-1),.negative,.multiple 196 (-1),.multiple 196 (-1),.multiple 195 (-1),.multiple 125 (-1),.multiple 126 (-1),.multiple 126 (-1),.multiple 117 (-1),.positive,.multiple 0 (-1),.negative,
.positive,.positive,.multiple 119 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 129 1,
.multiple 131 (-1),.negative,.multiple 130 (-1),.negative,.multiple 122 (-1),.multiple 122 (-1),.multiple 116 (-1),.positive,.multiple 1 (-1),.negative,.multiple 120 1,.negative,
.multiple 123 1,.negative,.positive,.positive,.multiple 192 1,.negative,.positive,.negative,.multiple 121 1,.negative,.positive,.positive,
.multiple 193 1,.negative,.positive,.positive,.negative,.negative,.negative,.negative,.positive,.multiple 128 1,.multiple 99 1,.multiple 127 1,
.positive,.multiple 197 1,.multiple 251 (-1),.negative,.multiple 235 (-1),.negative,.multiple 114 (-1),.multiple 114 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 134 (-1),.negative,.positive,.positive,.multiple 206 (-1),.negative,.multiple 14 (-1),.multiple 14 1,.multiple 25 (-1),.multiple 13 1,
.multiple 31 (-1),.multiple 12 1,.positive,.multiple 203 1,.multiple 247 (-1),.negative,.multiple 239 (-1),.negative,.positive,.positive,.positive,.positive,
.multiple 240 (-1),.negative,.multiple 205 (-1),.negative,.multiple 138 (-1),.multiple 100 (-1),.positive,.positive,.multiple 141 (-1),.multiple 101 (-1),.multiple 30 (-1),.multiple 24 1,
.multiple 204 (-1),.multiple 172 (-1),.positive,.positive,.multiple 140 (-1),.multiple 84 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_19_0.linear,Pascal199Case_19_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 19) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_19_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_19_0
