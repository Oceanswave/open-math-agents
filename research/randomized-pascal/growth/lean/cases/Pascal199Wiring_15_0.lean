import Pascal199Case_15_0

import Pascal199Observable

namespace Pascal199Wiring_15_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-5,-2],![0,1,-3,-4],![0,1,-3,-2],![0,1,-3,0],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,2,-1],![0,2,-4,-1],![0,2,-3,-5],![0,2,-3,-1],![0,2,-3,0],![0,2,-2,-1],![0,2,-2,1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,1],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,-2,-5],![0,3,-2,0],![0,3,-2,1],![0,3,-1,-4],![0,3,-1,2],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,-1],![2,-1,-5,-6],![2,-1,-5,-2],![2,-1,-3,-3],![2,-1,-3,-2],![2,-1,-2,-5],![2,-1,-2,-4],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,1],![2,-1,1,3],![2,-1,1,4],![2,-1,2,1],![2,-1,2,2],![2,-1,2,4],![2,-1,3,5],![2,-1,4,1],![2,-1,4,6],![2,0,-3,-3],![2,0,-3,-1],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-3],![2,0,-1,1],![2,0,0,-1],![2,0,1,-1],![2,0,2,-1],![2,1,-5,-2],![2,1,-3,-4],![2,1,-3,-2],![2,1,-3,0],![2,1,-2,-2],![2,1,-2,1],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,2,-1],![2,2,-2,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,2,-1],![2,3,-2,-4],![2,3,-2,1],![2,3,-1,-2],![2,3,0,-2],![2,3,0,-1],![2,3,2,-1],![2,4,-2,1],![2,4,-1,1],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,5,1,-2],![3,0,-2,-2],![3,0,-1,-1],![3,1,-2,-2],![3,1,-1,-1],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-4,-6],![4,1,-4,-1],![4,1,-3,-5],![4,1,-2,-4],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,2,-1],![4,2,-4,-1],![4,2,-3,-5],![4,2,-3,-1],![4,2,-3,0],![4,2,-2,-1],![4,2,-2,1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,1],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,3,-2,-4],![4,3,-2,1],![4,3,-1,-2],![4,3,0,-2],![4,3,0,-1],![4,3,2,-1],![4,4,-1,-3],![4,4,-1,2],![4,4,1,-2],![4,4,1,-1],![4,5,0,-3],![4,5,0,-2],![4,5,2,-1],![4,6,1,-1],![4,6,2,-1],![4,7,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,3,-2,-5],![6,3,-2,0],![6,3,-2,1],![6,3,-1,-4],![6,3,-1,2],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,2,-1],![6,4,-2,1],![6,4,-1,1],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,4,1,-1],![6,4,2,-1],![6,5,0,-3],![6,5,0,-2],![6,5,2,-1],![6,6,1,-2],![6,7,2,-1],![6,8,2,-1],![8,5,1,-2],![8,6,1,-1],![8,6,2,-1],![8,7,2,-1],![10,7,2,-1],![10,8,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 58 1,.multiple 59 1,.multiple 52 1,.multiple 54 1,.multiple 120 1,.multiple 121 1,.negative,.multiple 194 (-1),
.negative,.multiple 147 (-1),.multiple 53 (-1),.multiple 53 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 64 (-1),
.positive,.positive,.negative,.multiple 126 (-1),.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.multiple 119 1,.multiple 122 1,
.negative,.multiple 185 (-1),.negative,.multiple 146 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 148 (-1),.negative,.multiple 125 (-1),
.negative,.multiple 63 (-1),.positive,.positive,.negative,.multiple 65 (-1),.negative,.multiple 0 (-1),.negative,.multiple 123 (-1),.positive,.positive,
.negative,.multiple 62 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 58 1,.multiple 59 1,.multiple 52 1,.multiple 54 1,
.multiple 120 1,.multiple 121 1,.negative,.multiple 186 (-1),.negative,.multiple 147 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 149 (-1),.negative,.multiple 64 (-1),.negative,.multiple 126 (-1),.negative,.multiple 66 (-1),.negative,.multiple 67 (-1),.negative,.multiple 1 (-1),
.negative,.multiple 2 (-1),.multiple 57 1,.multiple 60 1,.multiple 51 1,.multiple 55 1,.multiple 119 1,.multiple 122 1,.negative,.multiple 146 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 65 (-1),.multiple 56 1,.multiple 61 1,.negative,.multiple 123 (-1),.negative,.multiple 62 (-1),
.positive,.positive,.multiple 40 (-1),.multiple 52 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 76 1,.multiple 109 1,.negative,.negative,
.multiple 142 1,.multiple 145 1,.multiple 83 (-1),.negative,.positive,.negative,.positive,.multiple 10 (-1),.positive,.multiple 7 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 44 1,.multiple 44 1,.multiple 71 1,.multiple 96 1,.negative,.negative,.multiple 87 (-1),.negative,
.multiple 47 (-1),.negative,.multiple 144 1,.multiple 144 1,.multiple 42 (-1),.negative,.positive,.multiple 23 (-1),.multiple 91 (-1),.negative,.multiple 154 1,.multiple 154 1,
.multiple 43 (-1),.negative,.multiple 193 1,.multiple 193 1,.multiple 80 (-1),.multiple 120 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 39 1,.multiple 49 1,.multiple 45 1,.multiple 50 1,.multiple 76 1,.multiple 109 1,
.negative,.negative,.negative,.negative,.multiple 83 (-1),.negative,.multiple 46 (-1),.negative,.multiple 41 (-1),.multiple 68 (-1),.positive,.multiple 10 (-1),
.positive,.multiple 7 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 71 1,.multiple 96 1,
.multiple 141 1,.multiple 143 1,.multiple 158 1,.multiple 170 1,.multiple 42 (-1),.negative,.positive,.multiple 48 1,.multiple 91 (-1),.negative,.multiple 43 (-1),.negative,
.negative,.positive,.negative,.multiple 0 (-1),.multiple 10 (-1),.positive,.multiple 23 (-1),.positive,.multiple 7 (-1),.positive,.negative,.multiple 3 1,
.negative,.multiple 5 1,.multiple 9 1,.multiple 9 1,.multiple 27 1,.multiple 13 1,.multiple 14 1,.multiple 14 1,.positive,.multiple 15 1,.negative,.multiple 11 1,
.positive,.positive,.negative,.multiple 8 1,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 20 (-1),.positive,
.negative,.multiple 16 1,.negative,.multiple 18 1,.multiple 28 1,.multiple 28 1,.positive,.multiple 29 1,.negative,.multiple 19 1,.negative,.multiple 21 1,
.negative,.multiple 24 1,.positive,.positive,.negative,.multiple 25 1,.negative,.positive,.negative,.multiple 32 1,.positive,.positive,
.negative,.multiple 34 1,.positive,.positive,.negative,.positive,.negative,.multiple 0 (-1),.multiple 112 (-1),.positive,.multiple 170 (-1),.positive,
.multiple 109 (-1),.positive,.negative,.multiple 105 1,.negative,.multiple 107 1,.multiple 111 1,.multiple 111 1,.multiple 174 1,.multiple 115 1,.multiple 116 1,.multiple 116 1,
.positive,.multiple 117 1,.negative,.multiple 113 1,.positive,.positive,.negative,.multiple 110 1,.negative,.positive,.negative,.positive,
.negative,.positive,.multiple 167 (-1),.positive,.negative,.multiple 163 1,.negative,.multiple 165 1,.multiple 175 1,.multiple 175 1,.positive,.multiple 176 1,
.negative,.multiple 166 1,.negative,.multiple 168 1,.negative,.multiple 171 1,.positive,.positive,.negative,.multiple 172 1,.negative,.positive,
.negative,.multiple 197 1,.positive,.positive,.negative,.multiple 199 1,.positive,.positive,.positive,.positive,.multiple 158 1,.multiple 184 1,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 155 (-1),.multiple 178 (-1),.negative,.negative,.multiple 72 (-1),.multiple 108 (-1),.negative,.multiple 8 1,
.negative,.positive,.multiple 102 1,.positive,.multiple 161 1,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 205 (-1),.multiple 205 (-1),.multiple 196 (-1),.multiple 204 (-1),.negative,.negative,.negative,.multiple 104 (-1),.negative,.multiple 103 (-1),.multiple 97 (-1),.multiple 97 (-1),
.negative,.multiple 25 1,.multiple 81 1,.positive,.negative,.multiple 162 (-1),.multiple 151 (-1),.multiple 151 (-1),.negative,.multiple 86 (-1),.multiple 70 (-1),.multiple 70 (-1),
.positive,.positive,.multiple 87 (-1),.multiple 184 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 90 1,.multiple 128 (-1),.negative,.negative,
.positive,.multiple 6 (-1),.negative,.multiple 110 1,.negative,.positive,.negative,.positive,.multiple 84 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 134 (-1),.multiple 134 (-1),.multiple 31 (-1),.multiple 133 (-1),.negative,.negative,.negative,.multiple 99 1,
.negative,.multiple 101 1,.positive,.positive,.negative,.multiple 172 1,.negative,.positive,.negative,.multiple 79 1,.multiple 94 1,.multiple 94 1,
.negative,.multiple 159 1,.positive,.positive,.negative,.multiple 124 (-1),.negative,.multiple 214 (-1),.multiple 10 (-1),.multiple 119 (-1),.multiple 23 (-1),.multiple 183 (-1),
.multiple 7 (-1),.multiple 118 (-1),.multiple 69 1,.negative,.multiple 106 1,.negative,.multiple 129 1,.multiple 129 1,.multiple 136 1,.multiple 188 1,.multiple 131 1,.multiple 131 1,
.positive,.multiple 215 1,.multiple 111 1,.negative,.positive,.positive,.multiple 75 1,.multiple 213 (-1),.multiple 116 1,.multiple 116 (-1),.multiple 102 1,.multiple 180 (-1),
.multiple 82 1,.multiple 211 (-1),.positive,.multiple 177 (-1),.multiple 150 1,.negative,.multiple 164 1,.negative,.multiple 190 1,.multiple 190 1,.positive,.multiple 216 1,
.multiple 152 1,.negative,.multiple 153 1,.multiple 210 (-1),.multiple 169 1,.multiple 175 (-1),.positive,.positive,.multiple 157 1,.multiple 208 (-1),.multiple 160 1,.multiple 206 (-1),
.multiple 195 1,.multiple 203 (-1),.positive,.positive,.multiple 198 1,.multiple 202 (-1),.positive,.positive,.negative,.multiple 124 (-1),.negative,.multiple 214 (-1),
.multiple 112 (-1),.multiple 119 (-1),.multiple 170 (-1),.multiple 183 (-1),.multiple 109 (-1),.multiple 118 (-1),.negative,.negative,.multiple 4 1,.negative,.multiple 179 1,.multiple 179 1,
.multiple 207 1,.multiple 212 1,.multiple 181 1,.multiple 181 1,.positive,.multiple 220 1,.multiple 9 1,.negative,.positive,.positive,.negative,.multiple 189 (-1),
.multiple 14 1,.multiple 14 (-1),.negative,.multiple 130 (-1),.negative,.multiple 187 (-1),.multiple 98 (-1),.multiple 127 (-1),.multiple 95 (-1),.negative,.multiple 17 1,.negative,
.multiple 218 1,.multiple 218 1,.positive,.multiple 222 1,.multiple 93 (-1),.negative,.multiple 92 (-1),.multiple 139 (-1),.multiple 22 1,.multiple 28 (-1),.positive,.positive,
.multiple 88 (-1),.multiple 137 (-1),.multiple 85 (-1),.multiple 135 (-1),.multiple 30 1,.multiple 38 (-1),.positive,.positive,.multiple 33 1,.multiple 37 (-1),.positive,.positive,
.positive,.positive,.multiple 158 1,.multiple 125 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 77 (-1),.multiple 132 1,.negative,.negative,
.positive,.positive,.multiple 75 1,.multiple 213 (-1),.multiple 116 1,.multiple 116 (-1),.multiple 174 1,.multiple 115 (-1),.multiple 201 1,.multiple 114 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 101 (-1),.multiple 101 (-1),.multiple 78 (-1),.multiple 29 1,.negative,.negative,.multiple 74 1,.multiple 219 (-1),
.multiple 100 1,.multiple 209 (-1),.positive,.positive,.multiple 157 1,.multiple 208 (-1),.multiple 200 1,.multiple 173 (-1),.multiple 73 1,.multiple 221 (-1),.positive,.positive,
.multiple 156 1,.multiple 217 (-1),.positive,.positive,.positive,.positive,.multiple 87 (-1),.multiple 125 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 182 1,.negative,.negative,.positive,.positive,.negative,.multiple 189 (-1),.multiple 14 1,.multiple 14 (-1),.multiple 27 1,.multiple 13 (-1),
.multiple 36 1,.multiple 12 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 103 1,.multiple 103 1,.positive,.multiple 176 1,
.negative,.negative,.negative,.multiple 191 (-1),.negative,.multiple 138 (-1),.positive,.positive,.multiple 88 (-1),.multiple 137 (-1),.multiple 35 1,.multiple 26 (-1),
.negative,.multiple 192 (-1),.positive,.positive,.multiple 89 (-1),.multiple 140 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_15_0.linear,Pascal199Case_15_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 15) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_15_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_15_0
