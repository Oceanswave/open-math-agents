import Pascal199Case_10_0

import Pascal199Observable

namespace Pascal199Wiring_10_0

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,2,-1],![0,1,-2,-5],![0,1,-2,-4],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-2,1],![0,1,-1,-3],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-1],![0,2,-1,-4],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,1,-1],![0,3,2,-1],![0,4,1,-2],![0,4,2,-1],![0,5,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-2],![1,1,1,-2],![1,1,1,-1],![1,2,-1,-1],![1,2,2,-1],![2,-4,-5,-2],![2,-4,-2,1],![2,-3,-2,-4],![2,-3,-2,1],![2,-3,-1,1],![2,-2,-5,-6],![2,-2,-5,-2],![2,-2,-3,-4],![2,-2,-3,-2],![2,-2,-3,0],![2,-2,-2,-3],![2,-2,-1,-2],![2,-2,0,-3],![2,-2,0,-1],![2,-2,0,1],![2,-2,0,3],![2,-2,1,-2],![2,-2,1,4],![2,-1,-3,-3],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-2,1],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,1,3],![2,-1,2,1],![2,-1,2,2],![2,-1,2,4],![2,0,-3,-3],![2,0,-3,-2],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,0],![2,0,0,-3],![2,0,0,-1],![2,0,2,-1],![2,1,-2,-5],![2,1,-2,-4],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-3],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,0,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-1],![2,3,2,-1],![2,4,1,-2],![2,4,2,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,-1,-1],![3,1,1,-2],![3,2,-1,-1],![3,2,2,-1],![4,-2,-4,-1],![4,-1,-4,-6],![4,-1,-4,-1],![4,-1,-3,-5],![4,-1,-3,-1],![4,-1,-3,0],![4,-1,-2,-4],![4,-1,-2,1],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,-1],![4,-1,2,-1],![4,-1,2,0],![4,-1,2,5],![4,0,-3,-5],![4,0,-2,-1],![4,0,-2,1],![4,0,-1,-2],![4,0,2,-1],![4,1,-2,-4],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,1],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-1],![4,3,2,-1],![4,4,2,-1],![4,5,2,-1],![5,2,-1,-1],![5,2,2,-1],![6,0,-2,1],![6,0,2,-1],![6,1,-2,-5],![6,1,-2,0],![6,1,-2,1],![6,1,-1,1],![6,1,0,-3],![6,1,0,-2],![6,1,1,-2],![6,1,2,-1],![6,2,-1,-4],![6,2,-1,2],![6,2,0,-3],![6,2,0,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![6,4,1,-2],![6,4,2,-1],![6,5,2,-1],![8,3,1,-1],![8,3,2,-1],![8,4,1,-2],![8,4,2,-1],![10,4,2,-1],![10,5,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 34 (-1),.multiple 57 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 82 1,.multiple 113 1,.negative,.negative,
.multiple 134 1,.multiple 140 1,.multiple 90 (-1),.negative,.positive,.negative,.positive,.multiple 9 (-1),.positive,.multiple 4 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 41 1,.multiple 41 1,.multiple 80 1,.multiple 100 1,.negative,.negative,.multiple 95 (-1),.negative,
.multiple 50 (-1),.negative,.multiple 138 1,.multiple 138 1,.multiple 39 (-1),.negative,.positive,.multiple 19 (-1),.multiple 98 (-1),.negative,.multiple 166 1,.multiple 166 1,
.multiple 40 (-1),.negative,.multiple 189 1,.multiple 189 1,.multiple 85 (-1),.multiple 124 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 32 1,.multiple 52 1,.multiple 42 1,.multiple 53 1,.multiple 82 1,.multiple 113 1,
.negative,.negative,.negative,.negative,.multiple 90 (-1),.negative,.multiple 49 (-1),.negative,.multiple 38 (-1),.multiple 60 (-1),.positive,.multiple 9 (-1),
.positive,.multiple 4 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 80 1,.multiple 100 1,
.multiple 133 1,.multiple 137 1,.multiple 169 1,.multiple 179 1,.multiple 39 (-1),.negative,.positive,.multiple 51 1,.multiple 98 (-1),.negative,.multiple 40 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 46 1,.multiple 45 1,.multiple 36 1,.multiple 34 1,.multiple 86 1,.multiple 85 1,.multiple 190 (-1),.negative,
.multiple 136 (-1),.negative,.multiple 35 (-1),.multiple 35 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 56 (-1),.negative,
.positive,.positive,.multiple 126 (-1),.negative,.positive,.negative,.multiple 15 (-1),.negative,.multiple 23 (-1),.negative,.multiple 87 1,.multiple 84 1,
.multiple 174 (-1),.negative,.multiple 135 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 139 (-1),.negative,.multiple 122 (-1),.negative,
.multiple 55 (-1),.negative,.positive,.positive,.multiple 58 (-1),.negative,.multiple 14 (-1),.negative,.multiple 107 (-1),.negative,.positive,.positive,
.multiple 54 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 46 1,.multiple 45 1,.multiple 36 1,.multiple 34 1,
.multiple 86 1,.multiple 85 1,.multiple 175 (-1),.negative,.multiple 136 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 141 (-1),.negative,.multiple 56 (-1),.negative,.multiple 126 (-1),.negative,.multiple 59 (-1),.negative,.multiple 61 (-1),.negative,.multiple 15 (-1),.negative,
.multiple 23 (-1),.negative,.multiple 47 1,.multiple 44 1,.multiple 37 1,.multiple 33 1,.multiple 87 1,.multiple 84 1,.multiple 135 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 58 (-1),.negative,.multiple 48 1,.multiple 43 1,.multiple 107 (-1),.negative,.multiple 54 (-1),.negative,
.positive,.positive,.multiple 14 (-1),.multiple 19 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 16 1,.multiple 5 (-1),.negative,.negative,
.positive,.positive,.multiple 28 (-1),.multiple 3 1,.multiple 13 (-1),.multiple 13 1,.multiple 12 (-1),.multiple 22 1,.multiple 11 (-1),.multiple 25 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 10 (-1),.multiple 10 (-1),.multiple 0 1,.multiple 6 (-1),.negative,.negative,.multiple 30 (-1),.multiple 2 1,
.multiple 27 (-1),.multiple 8 1,.positive,.positive,.multiple 26 (-1),.multiple 18 1,.multiple 21 (-1),.multiple 24 1,.multiple 31 (-1),.multiple 1 1,.positive,.positive,
.multiple 29 (-1),.multiple 17 1,.positive,.positive,.multiple 108 (-1),.positive,.multiple 199 (-1),.multiple 19 1,.multiple 84 (-1),.positive,.multiple 150 (-1),.positive,
.multiple 72 (-1),.positive,.negative,.multiple 67 1,.negative,.multiple 69 1,.multiple 73 1,.multiple 73 1,.multiple 153 1,.multiple 75 1,.multiple 89 1,.multiple 89 1,
.multiple 200 1,.multiple 97 1,.negative,.multiple 104 1,.positive,.positive,.multiple 209 (-1),.multiple 112 1,.multiple 121 (-1),.multiple 121 1,.multiple 172 (-1),.multiple 125 1,
.multiple 197 (-1),.multiple 128 1,.multiple 148 (-1),.positive,.negative,.multiple 143 1,.negative,.multiple 145 1,.multiple 156 1,.multiple 156 1,.multiple 192 1,.multiple 158 1,
.negative,.multiple 160 1,.multiple 211 (-1),.multiple 165 1,.multiple 185 (-1),.multiple 168 1,.positive,.positive,.multiple 207 (-1),.multiple 178 1,.multiple 203 (-1),.multiple 183 1,
.multiple 212 (-1),.multiple 193 1,.positive,.positive,.multiple 210 (-1),.multiple 201 1,.positive,.positive,.positive,.positive,.multiple 151 1,.multiple 179 1,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 149 (-1),.multiple 167 (-1),.negative,.negative,.multiple 71 (-1),.multiple 101 (-1),.multiple 28 (-1),.multiple 3 1,
.multiple 13 (-1),.multiple 13 1,.multiple 92 1,.multiple 125 1,.multiple 155 1,.multiple 184 1,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 196 (-1),.multiple 196 (-1),.multiple 191 (-1),.multiple 194 (-1),.negative,.negative,.multiple 132 (-1),.multiple 99 (-1),.multiple 129 (-1),.multiple 96 (-1),.multiple 81 (-1),.multiple 81 (-1),
.multiple 26 (-1),.multiple 18 1,.multiple 77 1,.multiple 127 1,.multiple 188 (-1),.multiple 159 (-1),.multiple 144 (-1),.multiple 144 (-1),.multiple 131 (-1),.multiple 79 (-1),.multiple 68 (-1),.multiple 68 (-1),
.positive,.positive,.multiple 122 (-1),.multiple 179 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 123 1,.multiple 114 (-1),.negative,.negative,
.positive,.positive,.multiple 209 (-1),.multiple 112 1,.multiple 121 (-1),.multiple 121 1,.multiple 120 (-1),.multiple 182 1,.multiple 119 (-1),.multiple 206 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 118 (-1),.multiple 118 (-1),.multiple 0 1,.multiple 115 (-1),.negative,.negative,.multiple 216 (-1),.multiple 111 1,
.multiple 208 (-1),.multiple 117 1,.positive,.positive,.multiple 207 (-1),.multiple 178 1,.multiple 181 (-1),.multiple 205 1,.multiple 218 (-1),.multiple 110 1,.positive,.positive,
.multiple 215 (-1),.multiple 177 1,.positive,.positive,.positive,.negative,.multiple 14 (-1),.negative,.positive,.multiple 105 (-1),.positive,.multiple 169 (-1),
.positive,.multiple 82 (-1),.multiple 62 1,.negative,.multiple 70 1,.negative,.multiple 104 1,.multiple 104 1,.multiple 120 1,.multiple 182 1,.multiple 121 1,.multiple 121 1,
.multiple 130 1,.positive,.multiple 106 1,.negative,.positive,.positive,.multiple 83 1,.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 161 (-1),.multiple 142 1,.negative,.multiple 146 1,.negative,.multiple 185 1,.multiple 185 1,.multiple 187 1,.positive,
.multiple 147 1,.negative,.multiple 162 1,.negative,.multiple 170 1,.negative,.positive,.positive,.multiple 171 1,.negative,.positive,.negative,
.multiple 195 1,.negative,.positive,.positive,.multiple 202 1,.negative,.positive,.positive,.multiple 108 (-1),.negative,.multiple 199 (-1),.negative,
.multiple 84 (-1),.multiple 105 (-1),.multiple 150 (-1),.multiple 169 (-1),.multiple 72 (-1),.multiple 82 (-1),.negative,.negative,.negative,.negative,.multiple 163 1,.multiple 163 1,
.multiple 198 1,.multiple 204 1,.multiple 173 1,.multiple 173 1,.multiple 214 1,.positive,.negative,.negative,.positive,.positive,.multiple 176 (-1),.negative,
.positive,.negative,.multiple 88 (-1),.negative,.multiple 152 (-1),.negative,.multiple 64 (-1),.multiple 102 (-1),.negative,.negative,.negative,.negative,
.multiple 213 1,.multiple 213 1,.multiple 217 1,.positive,.negative,.negative,.multiple 109 (-1),.negative,.multiple 10 1,.negative,.positive,.positive,
.multiple 93 (-1),.negative,.multiple 74 (-1),.negative,.multiple 7 1,.negative,.positive,.positive,.multiple 20 1,.negative,.positive,.positive,
.positive,.negative,.multiple 151 1,.negative,.positive,.positive,.positive,.multiple 95 1,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 154 (-1),.multiple 76 (-1),.multiple 91 (-1),.multiple 91 (-1),.multiple 65 (-1),.positive,.negative,.negative,
.positive,.positive,.multiple 83 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 66 (-1),.multiple 66 (-1),.multiple 63 (-1),.positive,.negative,.negative,.multiple 103 1,.negative,
.multiple 118 1,.negative,.positive,.positive,.multiple 171 1,.negative,.positive,.negative,.multiple 116 1,.negative,.positive,.positive,
.multiple 180 1,.negative,.positive,.positive,.positive,.negative,.multiple 122 (-1),.negative,.positive,.positive,.positive,.multiple 95 1,
.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 12 1,.multiple 22 1,.multiple 13 1,.multiple 13 1,
.multiple 186 1,.positive,.negative,.negative,.positive,.positive,.multiple 176 (-1),.negative,.positive,.negative,.positive,.negative,
.positive,.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 129 1,.multiple 129 1,.multiple 187 1,.positive,
.negative,.negative,.multiple 164 (-1),.negative,.multiple 94 (-1),.negative,.positive,.positive,.multiple 93 (-1),.negative,.positive,.negative,
.multiple 157 (-1),.negative,.positive,.positive,.multiple 78 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_10_0.linear,Pascal199Case_10_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 10) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_10_0.nonnegative x hx

#print axioms control

end Pascal199Wiring_10_0
