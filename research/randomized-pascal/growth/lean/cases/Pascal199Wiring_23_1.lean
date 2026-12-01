import Pascal199Case_23_1

import Pascal199Observable

namespace Pascal199Wiring_23_1

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-3],![0,0,2,-1],![0,0,3,-2],![0,0,3,-1],![0,1,-3,0],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-3],![0,1,0,-1],![0,1,1,-3],![0,2,-3,0],![0,2,-1,0],![0,2,0,-3],![0,2,1,-1],![0,3,-2,-2],![0,3,-2,0],![0,3,0,-2],![0,3,0,-1],![0,3,3,-2],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,-1,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,0],![2,-1,-5,-3],![2,-1,-5,-2],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,3],![2,-1,-1,-2],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-1],![2,-1,0,0],![2,-1,1,-3],![2,-1,1,-1],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,-1,2,1],![2,-1,3,2],![2,-1,4,1],![2,-1,4,3],![2,0,-5,-1],![2,0,-3,-2],![2,0,-3,-1],![2,0,-1,-3],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,2],![2,0,1,-2],![2,1,-3,-3],![2,1,-3,-1],![2,1,-3,0],![2,1,-3,1],![2,1,-3,2],![2,1,-2,0],![2,1,-2,1],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,1],![2,1,-1,3],![2,1,0,-3],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,1,2,-3],![2,1,3,-2],![2,1,3,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-1],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,-1,-2],![2,3,-1,1],![2,3,1,-2],![2,3,1,-1],![2,3,2,-3],![2,3,2,-1],![2,4,-1,-2],![2,4,-1,1],![2,4,1,-3],![2,4,1,-2],![2,4,3,-3],![2,4,3,-2],![2,4,3,-1],![2,5,-1,-2],![2,5,1,-3],![2,5,1,-2],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,-1],![4,1,-3,-2],![4,1,-2,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,1],![4,1,-1,3],![4,1,1,-1],![4,1,2,-3],![4,1,2,-1],![4,2,-3,-3],![4,2,-3,-2],![4,2,-3,-1],![4,2,-3,0],![4,2,-3,1],![4,2,-3,2],![4,2,-3,3],![4,2,-2,-3],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,1,-3],![4,2,1,-2],![4,2,1,-1],![4,2,3,-2],![4,3,-1,-2],![4,3,-1,1],![4,3,1,-2],![4,3,1,-1],![4,3,2,-3],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-3],![4,4,2,-1],![4,5,1,-1],![4,5,2,-3],![4,5,3,-2],![4,5,3,-1],![4,7,1,-1],![4,7,2,-3],![4,7,2,-2],![5,2,-1,0],![5,5,2,-1],![6,3,-3,2],![6,3,-2,-3],![6,3,-2,-2],![6,3,-2,-1],![6,3,-2,0],![6,3,-2,1],![6,3,-2,3],![6,3,-1,-3],![6,3,-1,-2],![6,3,-1,1],![6,3,-1,3],![6,3,0,-2],![6,3,0,-1],![6,3,1,-3],![6,3,1,-2],![6,3,2,-3],![6,3,2,-2],![6,3,3,-2],![6,3,3,-1],![6,4,-1,-2],![6,4,-1,1],![6,4,1,-3],![6,4,1,-2],![6,4,3,-3],![6,4,3,-2],![6,4,3,-1],![6,5,1,-1],![6,5,2,-3],![6,5,3,-2],![6,5,3,-1],![6,6,3,-2],![6,6,3,-1],![6,7,3,-2],![6,7,3,-1],![6,8,3,-2],![6,9,3,-2],![6,9,3,-1],![8,5,-1,-2],![8,5,1,-3],![8,5,1,-2],![8,7,3,-2],![8,7,3,-1],![10,7,1,-1],![10,7,2,-3],![10,7,2,-2],![10,8,3,-2],![12,9,3,-2],![12,9,3,-1]]

def wires : List Source := [
.positive,.negative,.multiple 40 (-1),.negative,.positive,.multiple 52 1,.positive,.multiple 51 1,.positive,.multiple 119 1,.multiple 192 (-1),.negative,
.multiple 143 (-1),.negative,.multiple 53 (-1),.multiple 53 (-1),.multiple 3 (-1),.multiple 0 (-1),.multiple 1 (-1),.multiple 1 (-1),.multiple 114 1,.positive,.multiple 50 (-1),.negative,
.positive,.positive,.multiple 112 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 117 1,
.multiple 180 (-1),.negative,.multiple 142 (-1),.negative,.multiple 47 1,.multiple 47 1,.multiple 115 1,.positive,.multiple 140 (-1),.negative,.multiple 111 (-1),.negative,
.multiple 43 (-1),.negative,.positive,.positive,.multiple 38 (-1),.negative,.positive,.negative,.multiple 110 (-1),.negative,.positive,.positive,
.multiple 37 (-1),.negative,.positive,.positive,.multiple 113 (-1),.negative,.positive,.negative,.positive,.multiple 52 1,.positive,.multiple 51 1,
.positive,.multiple 119 1,.multiple 183 (-1),.negative,.multiple 143 (-1),.negative,.multiple 41 1,.positive,.multiple 46 1,.positive,.multiple 114 1,.positive,
.multiple 141 (-1),.negative,.multiple 50 (-1),.negative,.multiple 112 (-1),.negative,.multiple 44 (-1),.negative,.multiple 39 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 49 1,.positive,.multiple 48 1,.positive,.multiple 117 1,.multiple 142 (-1),.negative,.multiple 115 1,.positive,
.positive,.positive,.positive,.positive,.multiple 38 (-1),.negative,.positive,.multiple 42 1,.multiple 110 (-1),.negative,.multiple 37 (-1),.negative,
.positive,.negative,.multiple 27 (-1),.negative,.positive,.multiple 45 1,.positive,.multiple 40 1,.positive,.multiple 113 1,.multiple 191 (-1),.negative,
.multiple 139 (-1),.negative,.multiple 54 (-1),.multiple 54 (-1),.multiple 16 (-1),.multiple 7 (-1),.multiple 10 (-1),.multiple 10 (-1),.multiple 73 1,.positive,.multiple 36 (-1),.negative,
.positive,.positive,.multiple 67 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 94 1,
.multiple 148 (-1),.negative,.multiple 138 (-1),.negative,.multiple 33 1,.multiple 33 1,.multiple 76 1,.positive,.multiple 136 (-1),.negative,.multiple 63 (-1),.negative,
.multiple 30 (-1),.negative,.positive,.positive,.multiple 25 (-1),.negative,.positive,.negative,.multiple 59 (-1),.negative,.positive,.positive,
.multiple 24 (-1),.negative,.positive,.positive,.multiple 70 (-1),.negative,.positive,.negative,.positive,.multiple 45 1,.positive,.multiple 40 1,
.positive,.multiple 113 1,.multiple 167 (-1),.negative,.multiple 139 (-1),.negative,.multiple 28 1,.positive,.multiple 32 1,.positive,.multiple 73 1,.positive,
.multiple 137 (-1),.negative,.multiple 36 (-1),.negative,.multiple 67 (-1),.negative,.multiple 31 (-1),.negative,.multiple 26 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 35 1,.positive,.multiple 34 1,.positive,.multiple 94 1,.multiple 138 (-1),.negative,.multiple 76 1,.positive,
.positive,.positive,.positive,.positive,.multiple 25 (-1),.negative,.positive,.multiple 29 1,.multiple 59 (-1),.negative,.multiple 24 (-1),.negative,
.multiple 99 (-1),.multiple 1 1,.multiple 197 (-1),.multiple 2 1,.multiple 94 (-1),.multiple 3 1,.multiple 159 (-1),.multiple 4 1,.multiple 91 (-1),.multiple 5 1,.multiple 211 (-1),.multiple 89 1,
.multiple 109 (-1),.multiple 90 1,.multiple 92 1,.multiple 92 1,.multiple 160 1,.multiple 93 1,.multiple 95 1,.multiple 95 1,.multiple 198 1,.multiple 96 1,.multiple 106 (-1),.multiple 98 1,
.multiple 202 1,.multiple 101 1,.multiple 205 (-1),.multiple 102 1,.multiple 103 (-1),.multiple 103 1,.multiple 166 (-1),.multiple 105 1,.multiple 196 (-1),.multiple 107 1,.multiple 158 (-1),.multiple 108 1,
.multiple 210 (-1),.multiple 156 1,.multiple 173 (-1),.multiple 157 1,.multiple 161 1,.multiple 161 1,.multiple 193 1,.multiple 162 1,.multiple 209 (-1),.multiple 163 1,.multiple 207 (-1),.multiple 164 1,
.multiple 171 (-1),.multiple 165 1,.multiple 168 1,.multiple 168 1,.multiple 204 (-1),.multiple 169 1,.multiple 201 (-1),.multiple 170 1,.multiple 208 (-1),.multiple 194 1,.multiple 199 1,.multiple 199 1,
.multiple 206 (-1),.multiple 200 1,.multiple 203 1,.multiple 203 1,.positive,.multiple 118 1,.positive,.multiple 182 1,.positive,.multiple 183 1,.positive,.multiple 223 1,
.positive,.multiple 224 1,.multiple 229 (-1),.negative,.multiple 226 (-1),.negative,.multiple 222 (-1),.multiple 222 (-1),.multiple 218 (-1),.multiple 221 (-1),.multiple 179 (-1),.multiple 179 (-1),
.multiple 155 (-1),.multiple 178 (-1),.multiple 123 (-1),.negative,.multiple 72 (-1),.multiple 104 (-1),.multiple 22 (-1),.multiple 12 1,.multiple 13 (-1),.multiple 13 1,.positive,.multiple 122 1,
.positive,.multiple 185 1,.positive,.multiple 225 1,.multiple 228 (-1),.negative,.multiple 227 (-1),.negative,.multiple 217 (-1),.multiple 217 (-1),.multiple 210 (-1),.multiple 216 (-1),
.multiple 190 (-1),.negative,.multiple 135 (-1),.negative,.multiple 129 (-1),.negative,.multiple 88 (-1),.multiple 88 (-1),.multiple 21 (-1),.multiple 17 1,.multiple 74 1,.multiple 128 1,
.multiple 189 (-1),.negative,.multiple 154 (-1),.multiple 154 (-1),.multiple 134 (-1),.multiple 75 (-1),.multiple 71 (-1),.multiple 71 (-1),.positive,.multiple 118 1,.multiple 63 (-1),.multiple 182 1,
.positive,.multiple 183 1,.positive,.multiple 223 1,.positive,.multiple 224 1,.multiple 240 (-1),.negative,.multiple 234 (-1),.negative,.multiple 187 (-1),.multiple 187 (-1),
.multiple 132 (-1),.multiple 186 (-1),.multiple 125 (-1),.multiple 125 (-1),.multiple 64 1,.multiple 124 (-1),.multiple 177 (-1),.negative,.multiple 151 1,.multiple 14 (-1),.multiple 205 (-1),.multiple 102 1,
.multiple 103 (-1),.multiple 103 1,.multiple 86 (-1),.multiple 176 1,.multiple 62 (-1),.multiple 220 1,.positive,.multiple 233 1,.multiple 239 (-1),.negative,.multiple 238 (-1),.negative,
.multiple 131 (-1),.multiple 131 (-1),.multiple 23 (-1),.multiple 130 (-1),.multiple 237 (-1),.negative,.multiple 232 (-1),.multiple 84 1,.multiple 215 (-1),.multiple 85 1,.multiple 87 1,.multiple 87 1,
.multiple 204 (-1),.multiple 169 1,.multiple 150 (-1),.multiple 214 1,.multiple 236 (-1),.multiple 60 1,.multiple 65 1,.multiple 65 1,.multiple 231 (-1),.multiple 149 1,.multiple 152 1,.multiple 152 1,
.multiple 10 (-1),.negative,.multiple 20 (-1),.negative,.multiple 7 (-1),.negative,.multiple 15 (-1),.negative,.multiple 6 (-1),.multiple 114 (-1),.multiple 68 1,.negative,
.multiple 100 1,.negative,.multiple 121 1,.multiple 121 1,.multiple 127 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,
.positive,.positive,.multiple 77 1,.negative,.positive,.negative,.positive,.negative,.multiple 79 1,.negative,.positive,.negative,
.positive,.negative,.positive,.negative,.positive,.positive,.positive,.positive,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.multiple 99 (-1),.negative,.multiple 197 (-1),.negative,.multiple 94 (-1),.negative,.multiple 159 (-1),.negative,
.multiple 91 (-1),.multiple 114 (-1),.multiple 153 (-1),.negative,.multiple 11 1,.negative,.multiple 175 1,.multiple 175 1,.multiple 213 1,.positive,.positive,.positive,
.positive,.positive,.positive,.negative,.positive,.positive,.multiple 147 (-1),.negative,.positive,.negative,.multiple 83 (-1),.negative,
.multiple 145 (-1),.negative,.multiple 81 (-1),.negative,.multiple 66 (-1),.negative,.positive,.negative,.positive,.positive,.positive,.positive,
.multiple 61 (-1),.negative,.multiple 58 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 57 (-1),.negative,.multiple 56 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,
.positive,.multiple 116 1,.positive,.multiple 111 1,.positive,.multiple 181 1,.multiple 188 (-1),.negative,.multiple 184 (-1),.negative,.multiple 177 (-1),.multiple 177 (-1),
.multiple 172 (-1),.multiple 97 (-1),.multiple 103 (-1),.multiple 103 (-1),.multiple 69 (-1),.positive,.multiple 9 (-1),.negative,.positive,.positive,.multiple 77 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 120 1,.multiple 133 (-1),.negative,.multiple 126 (-1),.negative,
.multiple 85 (-1),.multiple 85 (-1),.multiple 66 (-1),.positive,.multiple 19 (-1),.negative,.multiple 78 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.negative,.multiple 80 1,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.positive,.negative,.multiple 63 (-1),.negative,.positive,.multiple 116 1,.positive,.multiple 111 1,.positive,.multiple 181 1,.multiple 235 (-1),.negative,
.multiple 219 (-1),.negative,.multiple 123 (-1),.multiple 123 (-1),.multiple 18 (-1),.multiple 8 (-1),.multiple 13 (-1),.multiple 13 (-1),.positive,.positive,.multiple 98 (-1),.negative,
.positive,.positive,.multiple 147 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 174 1,
.multiple 230 (-1),.negative,.multiple 212 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 195 (-1),.negative,.multiple 146 (-1),.negative,
.multiple 82 (-1),.negative,.positive,.positive,.multiple 57 (-1),.negative,.positive,.negative,.multiple 144 (-1),.negative,.positive,.positive,
.multiple 55 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_23_1.linear,Pascal199Case_23_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 23) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_23_1.nonnegative x hx

#print axioms control

end Pascal199Wiring_23_1
