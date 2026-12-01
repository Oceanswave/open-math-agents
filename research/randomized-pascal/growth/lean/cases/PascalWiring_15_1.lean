import PascalFifth_15_1

import PascalOneFifth

namespace PascalWiring_15_1

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-3,0],![0,1,-2,-2],![0,1,-1,-1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,2,-3,-5],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,-2,-5],![0,3,-2,0],![0,3,-1,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,2,-1],![1,2,-1,-1],![2,-1,-5,-6],![2,-1,-5,-2],![2,-1,-3,-3],![2,-1,-3,-2],![2,-1,-2,-5],![2,-1,-2,-4],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,1],![2,-1,1,3],![2,-1,1,4],![2,-1,2,1],![2,-1,2,2],![2,-1,2,4],![2,-1,4,1],![2,-1,4,6],![2,0,-4,-5],![2,0,-3,-4],![2,0,-3,-3],![2,0,-3,-1],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-4],![2,0,-1,-3],![2,0,-1,1],![2,0,0,-1],![2,0,1,-1],![2,0,2,-1],![2,1,-5,-2],![2,1,-4,-2],![2,1,-3,-1],![2,1,-3,0],![2,1,-2,-2],![2,1,-1,-2],![2,1,-1,-1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,2,-1],![2,2,-2,-3],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,2,-1],![2,3,-2,-4],![2,3,-2,1],![2,3,-1,-2],![2,3,0,-2],![2,3,0,-1],![2,3,2,-1],![2,4,-2,1],![2,4,-1,-4],![2,4,-1,1],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,5,1,-2],![2,5,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,1,-2,-2],![3,1,-1,-1],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-6],![4,1,-4,-1],![4,1,-2,-4],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,1,-1],![4,1,2,-1],![4,2,-4,-1],![4,2,-3,-5],![4,2,-3,-1],![4,2,-2,-1],![4,2,-2,1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,1],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,3,-2,-4],![4,3,-2,1],![4,3,-1,-2],![4,3,0,-2],![4,3,0,-1],![4,3,2,-1],![4,4,-1,2],![4,4,1,-2],![4,4,1,-1],![4,5,0,-3],![4,5,0,-2],![4,6,1,-1],![4,6,2,-1],![4,7,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,3,-2,-5],![6,3,-2,0],![6,3,-2,1],![6,3,-1,-4],![6,3,-1,1],![6,3,-1,2],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,2,-1],![6,4,-2,1],![6,4,-1,-4],![6,4,-1,1],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,4,1,-1],![6,4,2,-1],![6,5,0,-3],![6,5,0,-2],![6,6,1,-2],![6,7,2,-1],![6,8,2,-1],![8,5,1,-2],![8,5,1,-1],![8,6,1,-1],![8,6,2,-1],![8,7,2,-1],![10,7,2,-1],![10,8,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 39 1,.multiple 40 1,.multiple 98 1,.multiple 99 1,.negative,.multiple 172 (-1),.negative,.multiple 165 (-1),
.multiple 35 (-1),.multiple 35 (-1),.positive,.positive,.negative,.multiple 129 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.multiple 97 1,.multiple 100 1,.negative,.multiple 164 (-1),.negative,.multiple 127 (-1),
.positive,.positive,.positive,.positive,.negative,.multiple 104 (-1),.negative,.multiple 43 (-1),.positive,.positive,.negative,.multiple 44 (-1),
.negative,.multiple 0 (-1),.multiple 38 1,.multiple 41 1,.negative,.multiple 102 (-1),.positive,.positive,.negative,.multiple 42 (-1),.positive,.positive,
.negative,.negative,.multiple 39 1,.multiple 40 1,.multiple 34 1,.multiple 36 1,.multiple 98 1,.multiple 99 1,.negative,.multiple 165 (-1),.negative,.multiple 128 (-1),
.positive,.positive,.positive,.positive,.negative,.multiple 130 (-1),.negative,.multiple 105 (-1),.negative,.multiple 45 (-1),.negative,.multiple 1 (-1),
.negative,.multiple 2 (-1),.multiple 33 1,.multiple 37 1,.multiple 97 1,.multiple 100 1,.negative,.multiple 164 (-1),.negative,.multiple 127 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 44 (-1),.negative,.multiple 0 (-1),.multiple 38 1,.multiple 41 1,.multiple 96 1,.multiple 101 1,
.negative,.multiple 102 (-1),.positive,.positive,.multiple 25 (-1),.multiple 34 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 53 1,.multiple 88 1,
.multiple 123 1,.multiple 126 1,.positive,.negative,.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 29 1,.multiple 29 1,.multiple 49 1,.multiple 74 1,.multiple 64 (-1),.negative,.multiple 30 (-1),.negative,.multiple 125 1,.multiple 125 1,
.multiple 27 (-1),.negative,.positive,.multiple 11 (-1),.positive,.multiple 31 1,.multiple 68 (-1),.negative,.multiple 134 1,.multiple 134 1,.multiple 28 (-1),.negative,
.multiple 171 1,.multiple 171 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 24 1,.multiple 32 1,.multiple 53 1,.multiple 88 1,.negative,.negative,.multiple 60 (-1),.negative,.multiple 26 (-1),.multiple 46 (-1),
.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 49 1,.multiple 74 1,.multiple 122 1,.multiple 124 1,.multiple 138 1,.multiple 150 1,.multiple 27 (-1),.negative,.positive,.multiple 11 (-1),.positive,.multiple 31 1,
.positive,.positive,.multiple 68 (-1),.negative,.negative,.positive,.negative,.multiple 0 (-1),.multiple 90 (-1),.positive,.multiple 88 (-1),.positive,
.negative,.multiple 84 1,.negative,.multiple 85 1,.multiple 89 1,.multiple 89 1,.multiple 154 1,.multiple 92 1,.negative,.multiple 86 1,.multiple 93 1,.multiple 93 1,
.positive,.multiple 94 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 147 (-1),.positive,
.negative,.multiple 144 1,.negative,.multiple 146 1,.multiple 155 1,.multiple 155 1,.positive,.multiple 156 1,.negative,.multiple 148 1,.negative,.multiple 151 1,
.positive,.positive,.negative,.multiple 152 1,.negative,.positive,.multiple 177 (-1),.positive,.negative,.multiple 175 1,.positive,.positive,
.negative,.multiple 178 1,.positive,.positive,.positive,.positive,.multiple 138 1,.multiple 163 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 135 (-1),.multiple 158 (-1),.multiple 50 (-1),.multiple 87 (-1),.negative,.positive,.multiple 81 1,.positive,.multiple 141 1,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 185 (-1),.multiple 185 (-1),.multiple 174 (-1),.multiple 183 (-1),.negative,.multiple 83 (-1),.negative,.multiple 82 (-1),
.multiple 75 (-1),.multiple 75 (-1),.negative,.multiple 12 1,.multiple 58 1,.positive,.multiple 142 1,.positive,.negative,.multiple 143 (-1),.multiple 132 (-1),.multiple 132 (-1),
.negative,.multiple 63 (-1),.multiple 48 (-1),.multiple 48 (-1),.positive,.positive,.multiple 64 (-1),.multiple 163 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 67 1,.multiple 107 (-1),.positive,.multiple 3 (-1),.negative,.positive,.negative,.positive,.multiple 61 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 114 (-1),.multiple 114 (-1),.multiple 18 (-1),.multiple 112 (-1),.negative,.multiple 77 1,.negative,.multiple 80 1,
.positive,.positive,.negative,.multiple 152 1,.negative,.positive,.multiple 57 (-1),.positive,.negative,.multiple 56 1,.multiple 70 1,.multiple 70 1,
.negative,.multiple 139 1,.positive,.positive,.negative,.multiple 103 (-1),.negative,.multiple 193 (-1),.multiple 5 (-1),.multiple 97 (-1),.multiple 4 (-1),.multiple 95 (-1),
.multiple 47 1,.negative,.multiple 72 1,.negative,.multiple 108 1,.multiple 108 1,.multiple 116 1,.multiple 167 1,.multiple 73 1,.negative,.multiple 110 1,.multiple 110 1,
.positive,.multiple 194 1,.positive,.positive,.multiple 93 1,.multiple 93 (-1),.multiple 81 1,.multiple 160 (-1),.multiple 59 1,.multiple 191 (-1),.positive,.multiple 157 (-1),
.multiple 131 1,.negative,.multiple 145 1,.negative,.multiple 168 1,.multiple 168 1,.positive,.multiple 195 1,.multiple 133 1,.multiple 190 (-1),.multiple 149 1,.multiple 155 (-1),
.positive,.positive,.multiple 137 1,.multiple 188 (-1),.multiple 140 1,.multiple 186 (-1),.multiple 142 1,.multiple 184 (-1),.multiple 173 1,.multiple 182 (-1),.positive,.positive,
.multiple 176 1,.multiple 181 (-1),.positive,.positive,.negative,.multiple 103 (-1),.negative,.multiple 193 (-1),.multiple 90 (-1),.multiple 97 (-1),.multiple 88 (-1),.multiple 95 (-1),
.negative,.negative,.negative,.negative,.multiple 159 1,.multiple 159 1,.multiple 187 1,.multiple 192 1,.negative,.negative,.multiple 161 1,.multiple 161 1,
.positive,.multiple 200 1,.positive,.positive,.multiple 8 1,.multiple 8 (-1),.negative,.multiple 109 (-1),.negative,.multiple 166 (-1),.multiple 76 (-1),.multiple 106 (-1),
.multiple 71 (-1),.negative,.multiple 9 1,.negative,.multiple 198 1,.multiple 198 1,.positive,.multiple 202 1,.multiple 69 (-1),.multiple 119 (-1),.multiple 10 1,.multiple 15 (-1),
.positive,.positive,.multiple 65 (-1),.multiple 117 (-1),.multiple 62 (-1),.multiple 115 (-1),.multiple 57 (-1),.multiple 113 (-1),.multiple 17 1,.multiple 23 (-1),.positive,.positive,
.multiple 19 1,.multiple 22 (-1),.positive,.positive,.positive,.positive,.multiple 138 1,.multiple 104 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 54 (-1),.multiple 111 1,.positive,.positive,.multiple 93 1,.multiple 93 (-1),.multiple 154 1,.multiple 92 (-1),.multiple 180 1,.multiple 91 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 80 (-1),.multiple 80 (-1),.multiple 55 (-1),.multiple 16 1,.multiple 52 1,.multiple 199 (-1),.multiple 79 1,.multiple 189 (-1),
.positive,.positive,.multiple 137 1,.multiple 188 (-1),.multiple 179 1,.multiple 153 (-1),.multiple 197 1,.multiple 78 (-1),.multiple 51 1,.multiple 201 (-1),.positive,.positive,
.multiple 136 1,.multiple 196 (-1),.positive,.positive,.positive,.positive,.multiple 64 (-1),.multiple 104 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 162 1,.positive,.positive,.multiple 8 1,.multiple 8 (-1),.multiple 14 1,.multiple 7 (-1),.multiple 21 1,.multiple 6 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 82 1,.multiple 82 1,.positive,.multiple 156 1,.negative,.multiple 169 (-1),.negative,.multiple 118 (-1),
.positive,.positive,.multiple 65 (-1),.multiple 117 (-1),.multiple 20 1,.multiple 13 (-1),.multiple 121 1,.positive,.negative,.multiple 170 (-1),.positive,.positive,
.multiple 66 (-1),.multiple 120 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_15_1.linear,PascalFifth_15_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 15) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_15_1.nonnegative x hx

#print axioms control

end PascalWiring_15_1
