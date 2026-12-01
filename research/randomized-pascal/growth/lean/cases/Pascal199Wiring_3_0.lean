import Pascal199Case_3_0

import Pascal199Observable

namespace Pascal199Wiring_3_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-6],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,1],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-4],![0,1,0,-2],![0,1,0,-1],![0,1,1,-3],![0,1,1,-2],![0,1,1,-1],![0,1,2,-2],![0,1,2,-1],![0,1,3,-1],![0,2,-1,-6],![0,2,-1,-5],![0,2,-1,-4],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,0],![0,2,-1,2],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-4],![0,2,1,-2],![0,2,2,-3],![0,2,2,-1],![0,2,3,-2],![0,2,4,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-3],![0,3,1,-2],![0,3,1,-1],![0,3,2,-3],![0,3,2,-1],![0,3,3,-2],![0,3,4,-1],![0,3,5,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,-2],![2,-1,-4,1],![2,-1,-3,1],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,3],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,0],![2,-1,1,1],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,-1,2],![2,0,-1,4],![2,0,1,-4],![2,0,1,-2],![2,0,2,-1],![2,1,-2,-6],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,1],![2,1,-1,-1],![2,1,-1,1],![2,1,0,-4],![2,1,0,-2],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,2,-1],![2,1,3,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,3,2,-1],![2,4,1,-2],![2,4,2,-1],![2,4,3,-2],![2,5,2,-2],![2,5,3,-1],![2,5,4,-1],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,-1],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,1],![4,1,-1,2],![4,1,-1,3],![4,1,0,-1],![4,1,1,-2],![4,1,2,-3],![4,1,2,-1],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-6],![4,2,-1,-5],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,0],![4,2,-1,2],![4,2,0,-5],![4,2,0,-3],![4,2,0,-1],![4,2,1,-4],![4,2,1,-2],![4,2,2,-3],![4,2,2,-1],![4,2,3,-2],![4,2,4,-1],![4,3,0,-1],![4,3,1,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,2,-1],![4,5,3,-1],![4,6,4,-1],![4,7,4,-1],![4,7,5,-1],![5,2,2,-1],![5,5,2,-1],![6,3,0,-5],![6,3,0,-4],![6,3,0,-2],![6,3,0,-1],![6,3,1,-3],![6,3,1,-2],![6,3,1,-1],![6,3,2,-3],![6,3,2,-1],![6,3,3,-2],![6,3,4,-1],![6,3,5,-1],![6,4,1,-2],![6,4,2,-1],![6,4,3,-2],![6,5,2,-1],![6,5,3,-1],![8,5,2,-2],![8,5,3,-1],![8,5,4,-1],![8,6,4,-1],![10,7,4,-1],![10,7,5,-1]]

def wires : List Source := [
.negative,.positive,.negative,.multiple 50 (-1),.multiple 73 1,.positive,.multiple 72 1,.positive,.multiple 137 1,.positive,.negative,.multiple 200 (-1),
.negative,.multiple 151 (-1),.multiple 75 (-1),.multiple 75 (-1),.multiple 14 (-1),.multiple 32 (-1),.multiple 15 (-1),.multiple 15 (-1),.positive,.multiple 89 1,.negative,.multiple 59 (-1),
.positive,.positive,.negative,.multiple 87 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.multiple 123 1,.positive,
.negative,.multiple 167 (-1),.negative,.multiple 150 (-1),.multiple 56 1,.multiple 56 1,.positive,.multiple 90 1,.negative,.multiple 148 (-1),.negative,.multiple 86 (-1),
.negative,.multiple 53 (-1),.positive,.positive,.negative,.multiple 48 (-1),.negative,.positive,.negative,.multiple 85 (-1),.positive,.positive,
.negative,.multiple 47 (-1),.positive,.positive,.negative,.multiple 88 (-1),.negative,.positive,.multiple 73 1,.positive,.multiple 72 1,.positive,
.multiple 137 1,.positive,.negative,.multiple 185 (-1),.negative,.multiple 151 (-1),.positive,.multiple 51 1,.positive,.multiple 55 1,.positive,.multiple 89 1,
.negative,.multiple 149 (-1),.negative,.multiple 59 (-1),.negative,.multiple 87 (-1),.negative,.multiple 54 (-1),.negative,.multiple 49 (-1),.negative,.positive,
.negative,.positive,.multiple 58 1,.positive,.multiple 57 1,.positive,.multiple 123 1,.positive,.negative,.multiple 150 (-1),.positive,.multiple 90 1,
.positive,.positive,.positive,.positive,.negative,.multiple 48 (-1),.multiple 52 1,.positive,.negative,.multiple 85 (-1),.negative,.multiple 47 (-1),
.positive,.positive,.multiple 61 (-1),.multiple 72 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 129 1,.multiple 135 1,.negative,.negative,
.multiple 153 1,.multiple 156 1,.multiple 131 (-1),.negative,.positive,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 65 1,.multiple 65 1,.multiple 128 1,.multiple 134 1,.negative,.negative,.multiple 132 (-1),.negative,
.multiple 68 (-1),.negative,.multiple 155 1,.multiple 155 1,.multiple 63 (-1),.negative,.positive,.multiple 2 (-1),.multiple 133 (-1),.negative,.multiple 192 1,.multiple 192 1,
.multiple 64 (-1),.negative,.multiple 201 1,.multiple 201 1,.multiple 130 (-1),.multiple 137 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 60 1,.multiple 70 1,.multiple 66 1,.multiple 71 1,.multiple 129 1,.multiple 135 1,
.negative,.negative,.negative,.negative,.multiple 131 (-1),.negative,.multiple 67 (-1),.negative,.multiple 62 (-1),.multiple 74 (-1),.positive,.multiple 1 (-1),
.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 128 1,.multiple 134 1,
.multiple 152 1,.multiple 154 1,.multiple 193 1,.multiple 194 1,.multiple 63 (-1),.negative,.positive,.multiple 69 1,.multiple 133 (-1),.negative,.multiple 64 (-1),.negative,
.negative,.multiple 15 (-1),.negative,.multiple 44 (-1),.multiple 1 (-1),.multiple 14 (-1),.multiple 2 (-1),.multiple 31 (-1),.multiple 0 (-1),.multiple 13 (-1),.multiple 3 1,.negative,
.multiple 10 1,.negative,.multiple 16 1,.multiple 16 1,.multiple 18 1,.multiple 33 1,.multiple 17 1,.multiple 17 1,.positive,.multiple 45 1,.multiple 11 1,.negative,
.positive,.positive,.multiple 4 1,.multiple 43 (-1),.multiple 12 1,.multiple 12 (-1),.multiple 8 1,.multiple 30 (-1),.multiple 6 1,.multiple 42 (-1),.multiple 9 1,.multiple 29 (-1),
.multiple 19 1,.negative,.multiple 26 1,.negative,.multiple 34 1,.multiple 34 1,.positive,.multiple 46 1,.multiple 20 1,.negative,.multiple 21 1,.multiple 41 (-1),
.multiple 27 1,.multiple 28 (-1),.positive,.positive,.multiple 22 1,.multiple 40 (-1),.multiple 23 1,.multiple 39 (-1),.multiple 35 1,.multiple 38 (-1),.positive,.positive,
.multiple 36 1,.multiple 37 (-1),.positive,.positive,.negative,.multiple 15 (-1),.negative,.multiple 44 (-1),.multiple 136 (-1),.multiple 14 (-1),.multiple 194 (-1),.multiple 31 (-1),
.multiple 135 (-1),.multiple 13 (-1),.negative,.multiple 81 1,.negative,.multiple 120 1,.multiple 140 1,.multiple 140 1,.multiple 196 1,.multiple 144 1,.multiple 141 1,.multiple 141 1,
.positive,.multiple 147 1,.negative,.positive,.positive,.positive,.negative,.multiple 83 1,.negative,.positive,.negative,.multiple 107 1,
.negative,.multiple 84 1,.multiple 189 (-1),.multiple 108 1,.negative,.multiple 161 1,.negative,.multiple 181 1,.multiple 197 1,.multiple 197 1,.positive,.multiple 199 1,
.negative,.multiple 162 1,.negative,.multiple 163 1,.negative,.positive,.positive,.positive,.negative,.multiple 164 1,.negative,.multiple 165 1,
.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.positive,.positive,.multiple 193 1,.positive,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 188 (-1),.negative,.negative,.negative,.multiple 114 (-1),.multiple 82 (-1),.multiple 4 1,.multiple 43 (-1),
.multiple 12 1,.multiple 12 (-1),.multiple 139 1,.positive,.multiple 195 1,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 146 (-1),.negative,.multiple 143 (-1),.multiple 104 (-1),.multiple 104 (-1),
.multiple 22 1,.multiple 40 (-1),.multiple 142 1,.multiple 98 1,.negative,.multiple 198 (-1),.multiple 158 (-1),.multiple 158 (-1),.multiple 101 (-1),.multiple 145 (-1),.multiple 77 (-1),.multiple 77 (-1),
.positive,.positive,.multiple 132 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.positive,.multiple 92 (-1),.negative,.negative,
.positive,.positive,.negative,.multiple 83 1,.negative,.positive,.multiple 118 (-1),.positive,.multiple 116 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 24 1,.multiple 97 (-1),.negative,.negative,.negative,.multiple 79 1,
.negative,.multiple 105 1,.positive,.positive,.negative,.multiple 164 1,.multiple 178 (-1),.positive,.negative,.multiple 78 1,.positive,.positive,
.negative,.multiple 159 1,.positive,.positive,.negative,.multiple 124 (-1),.negative,.multiple 211 (-1),.multiple 1 (-1),.multiple 123 (-1),.multiple 2 (-1),.multiple 184 (-1),
.multiple 0 (-1),.multiple 122 (-1),.multiple 112 1,.negative,.multiple 119 1,.negative,.multiple 125 1,.multiple 125 1,.multiple 127 1,.multiple 186 1,.multiple 126 1,.multiple 126 1,
.positive,.multiple 212 1,.multiple 120 1,.negative,.positive,.positive,.multiple 113 1,.multiple 210 (-1),.multiple 121 1,.multiple 121 (-1),.multiple 117 1,.multiple 183 (-1),
.multiple 115 1,.multiple 209 (-1),.multiple 118 1,.multiple 182 (-1),.multiple 172 1,.negative,.multiple 179 1,.negative,.multiple 187 1,.multiple 187 1,.positive,.multiple 213 1,
.multiple 173 1,.negative,.multiple 174 1,.multiple 208 (-1),.multiple 180 1,.multiple 181 (-1),.positive,.positive,.multiple 175 1,.multiple 207 (-1),.multiple 176 1,.multiple 206 (-1),
.multiple 202 1,.multiple 205 (-1),.positive,.positive,.multiple 203 1,.multiple 204 (-1),.positive,.positive,.negative,.multiple 124 (-1),.negative,.multiple 211 (-1),
.multiple 136 (-1),.multiple 123 (-1),.multiple 194 (-1),.multiple 184 (-1),.multiple 135 (-1),.multiple 122 (-1),.negative,.negative,.negative,.multiple 11 1,.multiple 190 1,.multiple 190 1,
.multiple 218 1,.multiple 216 1,.multiple 191 1,.multiple 191 1,.positive,.multiple 221 1,.negative,.positive,.positive,.positive,.negative,.multiple 169 (-1),
.negative,.positive,.negative,.multiple 110 (-1),.negative,.multiple 168 (-1),.multiple 139 (-1),.multiple 109 (-1),.negative,.multiple 97 (-1),.negative,.multiple 28 1,
.multiple 222 1,.multiple 222 1,.positive,.multiple 224 1,.negative,.multiple 96 (-1),.negative,.multiple 95 (-1),.negative,.positive,.positive,.positive,
.negative,.multiple 94 (-1),.negative,.multiple 93 (-1),.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,
.positive,.positive,.multiple 193 1,.multiple 86 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 138 (-1),.multiple 91 1,.negative,.negative,
.multiple 5 (-1),.positive,.multiple 113 1,.multiple 210 (-1),.multiple 121 1,.multiple 121 (-1),.multiple 189 1,.multiple 106 (-1),.multiple 217 1,.multiple 80 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 102 1,.multiple 220 (-1),
.multiple 103 1,.multiple 215 (-1),.positive,.positive,.multiple 175 1,.multiple 207 (-1),.multiple 214 1,.multiple 160 (-1),.multiple 76 1,.multiple 223 (-1),.multiple 100 1,.multiple 100 1,
.multiple 157 1,.multiple 219 (-1),.positive,.positive,.positive,.positive,.multiple 132 (-1),.multiple 86 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 166 1,.negative,.negative,.positive,.positive,.negative,.multiple 169 (-1),.negative,.positive,.multiple 9 (-1),.positive,
.multiple 7 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 104 1,.multiple 104 1,.multiple 177 1,.multiple 161 1,
.negative,.negative,.negative,.multiple 170 (-1),.negative,.multiple 111 (-1),.positive,.positive,.negative,.multiple 94 (-1),.multiple 25 (-1),.positive,
.negative,.multiple 171 (-1),.positive,.positive,.negative,.multiple 99 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_3_0.linear,Pascal199Case_3_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 3) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_3_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_3_0
