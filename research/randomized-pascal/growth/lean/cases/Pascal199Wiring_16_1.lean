import Pascal199Case_16_1

import Pascal199Observable

namespace Pascal199Wiring_16_1

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-3],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,0,-3],![0,2,1,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,-1,-1],![1,0,0,-3],![1,0,0,-2],![1,1,-2,-2],![1,1,-1,-1],![1,1,1,-2],![1,2,-1,-1],![1,2,2,-1],![2,-4,-1,-2],![2,-4,-1,1],![2,-3,-5,-4],![2,-3,-1,1],![2,-3,0,1],![2,-2,-5,-3],![2,-2,-5,-2],![2,-2,-3,-6],![2,-2,-3,-4],![2,-2,-3,-3],![2,-2,-3,-2],![2,-2,-3,-1],![2,-2,-1,-2],![2,-2,-1,1],![2,-2,1,-2],![2,-2,1,0],![2,-2,1,3],![2,-2,1,4],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,0,1],![2,-1,1,-1],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,1,4],![2,-1,2,1],![2,0,-3,-3],![2,0,-3,-1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,-1,2],![2,0,0,-3],![2,0,0,-1],![2,0,1,-2],![2,0,1,-1],![2,1,-2,-5],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-4],![2,1,-1,-3],![2,1,-1,-2],![2,1,-1,1],![2,1,0,-3],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,-1,1],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-2],![2,3,1,-1],![2,3,2,-1],![2,4,1,-2],![2,4,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,1,-2],![3,1,1,-1],![3,2,-1,-1],![3,2,2,-1],![4,-2,1,-1],![4,-1,-4,-3],![4,-1,-4,-1],![4,-1,-3,-6],![4,-1,-3,-5],![4,-1,-3,-4],![4,-1,-3,-3],![4,-1,-3,-2],![4,-1,-3,-1],![4,-1,-3,0],![4,-1,1,-1],![4,-1,1,2],![4,-1,2,-1],![4,-1,2,0],![4,-1,2,1],![4,-1,2,2],![4,-1,2,3],![4,-1,2,5],![4,0,-3,-1],![4,0,-2,-5],![4,0,-1,-2],![4,0,-1,1],![4,0,1,-1],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,1],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,3,1,-2],![4,3,1,-1],![4,3,2,-1],![4,4,1,-1],![4,5,2,-1],![5,2,-1,-1],![5,2,2,-1],![6,0,-3,-1],![6,1,-2,-5],![6,1,-2,-3],![6,1,-2,-2],![6,1,-2,-1],![6,1,-2,0],![6,1,-2,1],![6,1,-1,-2],![6,1,-1,1],![6,2,-1,-4],![6,2,-1,-3],![6,2,-1,0],![6,2,-1,2],![6,2,1,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![6,4,1,-2],![6,4,1,-1],![6,5,2,-1],![8,2,-1,1],![8,3,0,-1],![8,3,1,-1],![8,4,1,-2],![8,4,1,-1],![10,4,1,-1],![10,5,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 18 (-1),.multiple 43 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 71 1,.multiple 107 1,.negative,.negative,
.multiple 122 1,.multiple 127 1,.multiple 73 (-1),.negative,.positive,.negative,.positive,.multiple 9 (-1),.positive,.multiple 8 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 27 1,.multiple 27 1,.multiple 70 1,.multiple 91 1,.negative,.negative,.multiple 74 (-1),.negative,
.multiple 31 (-1),.negative,.multiple 125 1,.multiple 125 1,.multiple 20 (-1),.negative,.positive,.multiple 13 (-1),.multiple 75 (-1),.negative,.multiple 159 1,.multiple 159 1,
.multiple 21 (-1),.negative,.multiple 176 1,.multiple 176 1,.multiple 72 (-1),.multiple 112 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 17 1,.multiple 39 1,.multiple 28 1,.multiple 40 1,.multiple 71 1,.multiple 107 1,
.negative,.negative,.negative,.negative,.multiple 73 (-1),.negative,.multiple 30 (-1),.negative,.multiple 19 (-1),.multiple 45 (-1),.positive,.multiple 9 (-1),
.positive,.multiple 8 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 70 1,.multiple 91 1,
.multiple 121 1,.multiple 124 1,.multiple 160 1,.multiple 168 1,.multiple 20 (-1),.negative,.positive,.multiple 32 1,.multiple 75 (-1),.negative,.multiple 21 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 29 1,.multiple 23 1,.multiple 18 1,.multiple 76 1,.multiple 72 1,.multiple 175 (-1),.negative,
.multiple 120 (-1),.negative,.multiple 22 (-1),.multiple 22 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 38 (-1),.negative,
.positive,.positive,.multiple 109 (-1),.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 10 (-1),.negative,.multiple 79 1,.multiple 67 1,
.multiple 151 (-1),.negative,.multiple 119 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 123 (-1),.negative,.multiple 97 (-1),.negative,
.multiple 37 (-1),.negative,.positive,.positive,.multiple 41 (-1),.negative,.multiple 1 (-1),.negative,.multiple 84 (-1),.negative,.positive,.positive,
.multiple 36 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 29 1,.multiple 23 1,.multiple 18 1,
.multiple 76 1,.multiple 72 1,.multiple 156 (-1),.negative,.multiple 120 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 126 (-1),.negative,.multiple 38 (-1),.negative,.multiple 109 (-1),.negative,.multiple 42 (-1),.negative,.multiple 44 (-1),.negative,.multiple 4 (-1),.negative,
.multiple 10 (-1),.negative,.multiple 34 1,.multiple 26 1,.multiple 24 1,.multiple 16 1,.multiple 79 1,.multiple 67 1,.multiple 119 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 41 (-1),.negative,.multiple 35 1,.multiple 25 1,.multiple 84 (-1),.negative,.multiple 36 (-1),.negative,
.multiple 87 (-1),.positive,.multiple 180 (-1),.multiple 13 1,.multiple 67 (-1),.positive,.multiple 134 (-1),.positive,.multiple 55 (-1),.positive,.negative,.multiple 53 1,
.negative,.multiple 54 1,.multiple 56 1,.multiple 56 1,.multiple 135 1,.multiple 57 1,.multiple 68 1,.multiple 68 1,.multiple 181 1,.multiple 69 1,.negative,.multiple 86 1,
.multiple 188 1,.multiple 90 1,.multiple 192 (-1),.multiple 105 1,.multiple 106 (-1),.multiple 106 1,.multiple 155 (-1),.multiple 111 1,.multiple 179 (-1),.multiple 116 1,.multiple 133 (-1),.positive,
.negative,.multiple 131 1,.negative,.multiple 132 1,.multiple 136 1,.multiple 136 1,.multiple 177 1,.multiple 137 1,.negative,.multiple 147 1,.multiple 197 (-1),.multiple 153 1,
.multiple 171 (-1),.multiple 154 1,.multiple 157 1,.multiple 157 1,.multiple 191 (-1),.multiple 166 1,.multiple 187 (-1),.multiple 170 1,.multiple 198 (-1),.multiple 178 1,.multiple 183 1,.multiple 183 1,
.multiple 196 (-1),.multiple 186 1,.multiple 189 1,.multiple 189 1,.positive,.positive,.multiple 143 1,.multiple 168 1,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 142 (-1),.multiple 161 (-1),.negative,.negative,.multiple 61 (-1),.multiple 93 (-1),.multiple 15 (-1),.multiple 6 1,.multiple 7 (-1),.multiple 7 1,.multiple 80 1,.multiple 111 1,
.multiple 144 1,.multiple 172 1,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.multiple 118 (-1),.multiple 82 (-1),.multiple 115 (-1),.multiple 81 (-1),.multiple 78 (-1),.multiple 78 (-1),.multiple 14 (-1),.multiple 11 1,.multiple 62 1,.multiple 114 1,
.multiple 174 (-1),.multiple 145 (-1),.multiple 140 (-1),.multiple 140 (-1),.multiple 117 (-1),.multiple 63 (-1),.multiple 60 (-1),.multiple 60 (-1),.positive,.positive,.multiple 97 (-1),.multiple 168 1,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 98 1,.multiple 108 (-1),.negative,.negative,.multiple 164 1,.multiple 0 (-1),.multiple 192 (-1),.multiple 105 1,
.multiple 106 (-1),.multiple 106 1,.multiple 103 (-1),.multiple 167 1,.multiple 96 (-1),.multiple 195 1,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 203 (-1),.multiple 101 1,.multiple 194 (-1),.multiple 102 1,.multiple 104 1,.multiple 104 1,
.multiple 191 (-1),.multiple 166 1,.multiple 163 (-1),.multiple 193 1,.multiple 205 (-1),.multiple 95 1,.multiple 100 1,.multiple 100 1,.multiple 202 (-1),.multiple 162 1,.multiple 165 1,.multiple 165 1,
.positive,.negative,.multiple 1 (-1),.negative,.positive,.multiple 92 (-1),.positive,.multiple 160 (-1),.positive,.multiple 71 (-1),.multiple 46 1,.negative,
.multiple 58 1,.negative,.multiple 86 1,.multiple 86 1,.multiple 103 1,.multiple 167 1,.multiple 106 1,.multiple 106 1,.multiple 113 1,.positive,.positive,.negative,
.positive,.positive,.multiple 83 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 150 (-1),
.multiple 128 1,.negative,.multiple 138 1,.negative,.multiple 171 1,.multiple 171 1,.multiple 173 1,.positive,.multiple 141 1,.negative,.positive,.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.multiple 87 (-1),.negative,.multiple 180 (-1),.negative,.multiple 67 (-1),.multiple 92 (-1),.multiple 134 (-1),.multiple 160 (-1),
.multiple 55 (-1),.multiple 71 (-1),.negative,.negative,.negative,.negative,.multiple 148 1,.multiple 148 1,.multiple 184 1,.multiple 190 1,.multiple 158 1,.multiple 158 1,
.multiple 200 1,.positive,.positive,.negative,.positive,.positive,.multiple 152 (-1),.negative,.positive,.negative,.multiple 65 (-1),.negative,
.multiple 129 (-1),.negative,.multiple 48 (-1),.multiple 94 (-1),.multiple 110 (-1),.negative,.multiple 5 (-1),.negative,.multiple 201 1,.multiple 201 1,.multiple 204 1,.positive,
.multiple 99 (-1),.negative,.multiple 85 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 64 (-1),.negative,.multiple 51 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.negative,.multiple 143 1,.negative,
.positive,.positive,.positive,.multiple 74 1,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 139 (-1),.multiple 59 (-1),.multiple 77 (-1),.multiple 77 (-1),.multiple 50 (-1),.positive,.positive,.negative,.positive,.positive,.multiple 83 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 89 1,.multiple 110 (-1),.negative,.multiple 104 (-1),.negative,
.multiple 49 (-1),.multiple 49 (-1),.multiple 47 (-1),.positive,.multiple 2 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.positive,.negative,.multiple 97 (-1),.negative,.positive,.positive,.positive,.multiple 74 1,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 3 1,.multiple 12 1,.multiple 7 1,.multiple 7 1,.multiple 169 1,.positive,.multiple 88 (-1),.negative,
.positive,.positive,.multiple 152 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 149 1,
.multiple 199 (-1),.negative,.multiple 185 (-1),.negative,.multiple 115 1,.multiple 115 1,.multiple 173 1,.positive,.multiple 182 (-1),.negative,.multiple 146 (-1),.negative,
.multiple 66 (-1),.negative,.positive,.positive,.multiple 64 (-1),.negative,.positive,.negative,.multiple 130 (-1),.negative,.positive,.positive,
.multiple 52 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_16_1.linear,Pascal199Case_16_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 16) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_16_1.nonnegative x hx

#print axioms control

end Pascal199Wiring_16_1
