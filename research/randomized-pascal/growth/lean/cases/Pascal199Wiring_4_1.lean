import Pascal199Case_4_1

import Pascal199Observable

namespace Pascal199Wiring_4_1

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-3,-4],![0,1,-3,0],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,-2],![0,1,-1,-1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,2,-3,-5],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,-2,-5],![0,3,-2,0],![0,3,-1,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,-1],![2,-1,-5,-6],![2,-1,-5,-2],![2,-1,-3,-3],![2,-1,-3,-2],![2,-1,-2,-5],![2,-1,-2,-4],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,1],![2,-1,1,3],![2,-1,1,4],![2,-1,2,1],![2,-1,2,2],![2,-1,2,4],![2,-1,3,5],![2,-1,4,1],![2,-1,4,6],![2,0,-3,-3],![2,0,-3,-1],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-3],![2,0,-1,1],![2,0,0,-1],![2,0,1,-1],![2,0,2,-1],![2,1,-5,-2],![2,1,-3,-4],![2,1,-3,-2],![2,1,-3,0],![2,1,-2,-2],![2,1,-2,1],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,2,-1],![2,2,-2,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,2,-1],![2,3,-2,-4],![2,3,-2,1],![2,3,-1,-2],![2,3,0,-2],![2,3,0,-1],![2,3,2,-1],![2,4,-2,1],![2,4,-1,1],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,5,1,-2],![3,0,-2,-2],![3,0,-1,-1],![3,1,-2,-2],![3,1,-1,-1],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-4,-6],![4,1,-4,-1],![4,1,-3,-5],![4,1,-2,-4],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,2,-1],![4,2,-4,-1],![4,2,-3,-5],![4,2,-3,-1],![4,2,-3,0],![4,2,-2,-1],![4,2,-2,1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,1],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,3,-2,-4],![4,3,-2,1],![4,3,-1,-2],![4,3,0,-2],![4,3,0,-1],![4,3,2,-1],![4,4,-1,-3],![4,4,-1,2],![4,4,1,-2],![4,4,1,-1],![4,5,0,-3],![4,5,0,-2],![4,5,2,-1],![4,6,1,-1],![4,6,2,-1],![4,7,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,3,-2,-5],![6,3,-2,0],![6,3,-2,1],![6,3,-1,-4],![6,3,-1,2],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,2,-1],![6,4,-2,1],![6,4,-1,1],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,4,1,-1],![6,4,2,-1],![6,5,0,-3],![6,5,0,-2],![6,5,2,-1],![6,6,1,-2],![6,7,2,-1],![6,8,2,-1],![8,5,1,-2],![8,6,1,-1],![8,6,2,-1],![8,7,2,-1],![10,7,2,-1],![10,8,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 40 (-1),.multiple 28 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 97 1,.multiple 64 1,.negative,.negative,
.multiple 133 1,.multiple 130 1,.negative,.multiple 71 (-1),.negative,.positive,.multiple 8 (-1),.positive,.multiple 5 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 32 1,.multiple 32 1,.multiple 84 1,.multiple 59 1,.negative,.negative,.negative,.multiple 75 (-1),
.negative,.multiple 35 (-1),.multiple 132 1,.multiple 132 1,.negative,.multiple 30 (-1),.multiple 14 (-1),.positive,.negative,.multiple 79 (-1),.multiple 142 1,.multiple 142 1,
.negative,.multiple 31 (-1),.multiple 181 1,.multiple 181 1,.multiple 108 (-1),.multiple 68 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 37 1,.multiple 27 1,.multiple 38 1,.multiple 33 1,.multiple 97 1,.multiple 64 1,
.negative,.negative,.negative,.negative,.negative,.multiple 71 (-1),.negative,.multiple 34 (-1),.multiple 56 (-1),.multiple 29 (-1),.multiple 8 (-1),.positive,
.multiple 5 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 84 1,.multiple 59 1,
.multiple 131 1,.multiple 129 1,.multiple 158 1,.multiple 146 1,.negative,.multiple 30 (-1),.multiple 36 1,.positive,.negative,.multiple 79 (-1),.negative,.multiple 31 (-1),
.negative,.negative,.negative,.negative,.multiple 47 1,.multiple 46 1,.multiple 42 1,.multiple 40 1,.multiple 109 1,.multiple 108 1,.multiple 182 (-1),.negative,
.multiple 135 (-1),.negative,.multiple 41 (-1),.multiple 41 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 52 (-1),.negative,
.positive,.positive,.multiple 114 (-1),.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.negative,.multiple 110 1,.multiple 107 1,
.multiple 173 (-1),.negative,.multiple 134 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 136 (-1),.negative,.multiple 113 (-1),.negative,
.multiple 51 (-1),.negative,.positive,.positive,.multiple 53 (-1),.negative,.multiple 0 (-1),.negative,.multiple 111 (-1),.negative,.positive,.positive,
.multiple 50 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 47 1,.multiple 46 1,.multiple 42 1,.multiple 40 1,
.multiple 109 1,.multiple 108 1,.multiple 174 (-1),.negative,.multiple 135 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 137 (-1),.negative,.multiple 52 (-1),.negative,.multiple 114 (-1),.negative,.multiple 54 (-1),.negative,.multiple 55 (-1),.negative,.multiple 1 (-1),.negative,
.multiple 2 (-1),.negative,.multiple 48 1,.multiple 45 1,.multiple 43 1,.multiple 39 1,.multiple 110 1,.multiple 107 1,.multiple 134 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 53 (-1),.negative,.multiple 49 1,.multiple 44 1,.multiple 111 (-1),.negative,.multiple 50 (-1),.negative,
.multiple 112 (-1),.negative,.multiple 202 (-1),.negative,.multiple 107 (-1),.multiple 8 (-1),.multiple 171 (-1),.multiple 14 (-1),.multiple 106 (-1),.multiple 5 (-1),.negative,.multiple 57 1,
.negative,.multiple 94 1,.multiple 117 1,.multiple 117 1,.multiple 176 1,.multiple 124 1,.multiple 119 1,.multiple 119 1,.multiple 203 1,.positive,.negative,.multiple 99 1,
.positive,.positive,.multiple 201 (-1),.multiple 63 1,.multiple 104 (-1),.multiple 104 1,.multiple 168 (-1),.multiple 90 1,.multiple 199 (-1),.multiple 70 1,.multiple 165 (-1),.positive,
.negative,.multiple 138 1,.negative,.multiple 152 1,.multiple 178 1,.multiple 178 1,.multiple 204 1,.positive,.negative,.multiple 140 1,.multiple 198 (-1),.multiple 141 1,
.multiple 163 (-1),.multiple 157 1,.positive,.positive,.multiple 196 (-1),.multiple 145 1,.multiple 194 (-1),.multiple 148 1,.multiple 191 (-1),.multiple 183 1,.positive,.positive,
.multiple 190 (-1),.multiple 186 1,.positive,.positive,.positive,.positive,.multiple 172 1,.multiple 146 1,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 166 (-1),.multiple 143 (-1),.negative,.negative,.multiple 96 (-1),.multiple 60 (-1),.multiple 6 1,.negative,.positive,.negative,.positive,.multiple 90 1,
.positive,.multiple 149 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 193 (-1),.multiple 193 (-1),.multiple 192 (-1),.multiple 184 (-1),
.negative,.negative,.multiple 92 (-1),.negative,.multiple 91 (-1),.negative,.multiple 85 (-1),.multiple 85 (-1),.multiple 15 1,.negative,.positive,.multiple 69 1,
.multiple 150 (-1),.negative,.multiple 139 (-1),.multiple 139 (-1),.multiple 74 (-1),.negative,.multiple 58 (-1),.multiple 58 (-1),.positive,.positive,.multiple 113 (-1),.multiple 146 1,
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 120 1,.multiple 65 (-1),.negative,.negative,.positive,.positive,.multiple 201 (-1),.multiple 63 1,
.multiple 104 (-1),.multiple 104 1,.multiple 103 (-1),.multiple 162 1,.multiple 102 (-1),.multiple 189 1,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 89 (-1),.multiple 89 (-1),.multiple 19 1,.multiple 66 (-1),.negative,.negative,.multiple 207 (-1),.multiple 62 1,.multiple 197 (-1),.multiple 88 1,.positive,.positive,
.multiple 196 (-1),.multiple 145 1,.multiple 161 (-1),.multiple 188 1,.multiple 209 (-1),.multiple 61 1,.positive,.positive,.multiple 205 (-1),.multiple 144 1,.positive,.positive,
.positive,.negative,.multiple 0 (-1),.negative,.positive,.multiple 100 (-1),.positive,.multiple 158 (-1),.positive,.multiple 97 (-1),.multiple 93 1,.negative,
.multiple 95 1,.negative,.multiple 99 1,.multiple 99 1,.multiple 103 1,.multiple 162 1,.multiple 104 1,.multiple 104 1,.multiple 105 1,.positive,.multiple 101 1,.negative,
.positive,.positive,.multiple 98 1,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 155 (-1),
.multiple 151 1,.negative,.multiple 153 1,.negative,.multiple 163 1,.multiple 163 1,.multiple 164 1,.positive,.multiple 154 1,.negative,.multiple 156 1,.negative,
.multiple 159 1,.negative,.positive,.positive,.multiple 160 1,.negative,.positive,.negative,.multiple 185 1,.negative,.positive,.positive,
.multiple 187 1,.negative,.positive,.positive,.multiple 112 (-1),.negative,.multiple 202 (-1),.negative,.multiple 107 (-1),.multiple 100 (-1),.multiple 171 (-1),.multiple 158 (-1),
.multiple 106 (-1),.multiple 97 (-1),.negative,.negative,.negative,.multiple 3 1,.multiple 167 1,.multiple 167 1,.multiple 200 1,.multiple 195 1,.multiple 169 1,.multiple 169 1,
.multiple 208 1,.positive,.negative,.multiple 7 1,.positive,.positive,.multiple 177 (-1),.negative,.multiple 11 (-1),.multiple 11 1,.multiple 118 (-1),.negative,
.multiple 175 (-1),.negative,.multiple 115 (-1),.multiple 86 (-1),.negative,.multiple 83 (-1),.negative,.multiple 12 1,.multiple 206 1,.multiple 206 1,.multiple 210 1,.positive,
.negative,.multiple 81 (-1),.multiple 127 (-1),.multiple 80 (-1),.multiple 18 (-1),.multiple 13 1,.positive,.positive,.multiple 125 (-1),.multiple 76 (-1),.multiple 123 (-1),.multiple 73 (-1),
.multiple 26 (-1),.multiple 20 1,.positive,.positive,.multiple 25 (-1),.multiple 22 1,.positive,.positive,.positive,.positive,.multiple 172 1,.multiple 75 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 116 (-1),.multiple 78 1,.negative,.negative,.multiple 4 (-1),.positive,.multiple 98 1,.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 72 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 122 (-1),.multiple 122 (-1),.multiple 121 (-1),.multiple 21 (-1),.negative,.negative,.multiple 87 1,.negative,.multiple 89 1,.negative,.positive,.positive,
.multiple 160 1,.negative,.positive,.negative,.multiple 67 1,.negative,.multiple 82 1,.multiple 82 1,.multiple 147 1,.negative,.positive,.positive,
.positive,.positive,.multiple 113 (-1),.multiple 75 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 170 1,.positive,.negative,.negative,
.positive,.positive,.multiple 177 (-1),.negative,.multiple 11 (-1),.multiple 11 1,.multiple 10 (-1),.multiple 17 1,.multiple 9 (-1),.multiple 24 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 91 1,.multiple 91 1,.multiple 164 1,.positive,.negative,.negative,.multiple 179 (-1),.negative,
.multiple 126 (-1),.negative,.positive,.positive,.multiple 125 (-1),.multiple 76 (-1),.multiple 16 (-1),.multiple 23 1,.multiple 180 (-1),.negative,.positive,.positive,
.multiple 128 (-1),.multiple 77 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_4_1.linear,Pascal199Case_4_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 4) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_4_1.nonnegative x hx

#print axioms control

end Pascal199Wiring_4_1
