import PascalFifth_9_1

import PascalOneFifth

namespace PascalWiring_9_1

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-3],![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,0,3,-2],![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,2],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,-2],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,-6],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,1,4],![2,-1,1,6],![2,-1,2,-2],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-5],![2,0,-1,-4],![2,0,-1,-1],![2,0,-1,1],![2,0,0,-3],![2,0,1,-1],![2,0,2,-1],![2,0,3,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,0],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,2],![2,1,-1,4],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,2,-1],![2,1,3,-2],![2,1,4,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-4],![2,3,1,-2],![2,3,2,-2],![2,3,2,-1],![2,4,1,-4],![2,4,1,-3],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,4,3,-1],![2,5,2,-2],![2,5,3,-1],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,-1],![4,1,-2,2],![4,1,-1,-6],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,1],![4,2,-1,2],![4,2,-1,3],![4,2,-1,4],![4,2,0,-5],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,3,-1],![4,2,4,-1],![4,2,5,-1],![4,3,0,-1],![4,3,1,-4],![4,3,1,-2],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,2,-1],![4,5,2,-3],![4,5,3,-2],![4,6,3,-1],![4,6,4,-1],![4,7,4,-1],![5,2,2,-1],![5,5,2,-1],![6,3,0,-5],![6,3,0,-4],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,2,-1],![6,4,1,-4],![6,4,1,-3],![6,4,1,-2],![6,4,1,-1],![6,4,2,-1],![6,4,3,-1],![6,5,2,-3],![6,5,3,-2],![6,6,3,-2],![6,7,4,-1],![6,8,5,-1],![8,5,2,-2],![8,5,3,-1],![8,6,3,-1],![8,6,4,-1],![8,7,4,-1],![10,7,4,-1],![10,8,5,-1]]

def wires : List Source := [
.negative,.positive,.negative,.multiple 37 (-1),.multiple 44 1,.positive,.multiple 110 1,.positive,.negative,.multiple 176 (-1),.negative,.multiple 169 (-1),
.multiple 45 (-1),.multiple 45 (-1),.multiple 1 (-1),.multiple 3 (-1),.negative,.multiple 131 (-1),.multiple 2 (-1),.multiple 2 (-1),.positive,.multiple 104 1,.positive,.positive,
.negative,.positive,.negative,.positive,.negative,.positive,.multiple 108 1,.positive,.negative,.multiple 168 (-1),.negative,.multiple 130 (-1),
.multiple 41 1,.multiple 41 1,.positive,.multiple 105 1,.negative,.multiple 102 (-1),.negative,.multiple 40 (-1),.positive,.positive,.negative,.multiple 35 (-1),
.negative,.positive,.multiple 39 1,.positive,.negative,.multiple 101 (-1),.positive,.positive,.negative,.multiple 34 (-1),.positive,.positive,
.negative,.positive,.multiple 44 1,.positive,.multiple 43 1,.positive,.multiple 110 1,.positive,.negative,.multiple 169 (-1),.negative,.multiple 132 (-1),
.positive,.multiple 38 1,.positive,.multiple 104 1,.negative,.multiple 129 (-1),.negative,.multiple 103 (-1),.negative,.multiple 36 (-1),.negative,.positive,
.negative,.positive,.multiple 42 1,.positive,.multiple 108 1,.positive,.negative,.multiple 168 (-1),.negative,.multiple 130 (-1),.positive,.multiple 105 1,
.positive,.positive,.positive,.positive,.negative,.multiple 35 (-1),.negative,.positive,.multiple 39 1,.positive,.multiple 106 1,.positive,
.negative,.multiple 101 (-1),.positive,.positive,.multiple 26 (-1),.multiple 43 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 57 1,.multiple 95 1,
.multiple 125 1,.multiple 128 1,.positive,.negative,.positive,.multiple 10 (-1),.positive,.multiple 9 (-1),.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 30 1,.multiple 30 1,.multiple 56 1,.multiple 82 1,.multiple 59 (-1),.negative,.multiple 31 (-1),.negative,.multiple 127 1,.multiple 127 1,
.multiple 28 (-1),.negative,.positive,.multiple 18 (-1),.positive,.multiple 32 1,.multiple 60 (-1),.negative,.multiple 144 1,.multiple 144 1,.multiple 29 (-1),.negative,
.multiple 175 1,.multiple 175 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 25 1,.multiple 33 1,.multiple 57 1,.multiple 95 1,.negative,.negative,.multiple 58 (-1),.negative,.multiple 27 (-1),.multiple 46 (-1),
.positive,.multiple 10 (-1),.positive,.multiple 9 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 56 1,.multiple 82 1,.multiple 124 1,.multiple 126 1,.multiple 145 1,.multiple 159 1,.multiple 28 (-1),.negative,.positive,.multiple 18 (-1),.positive,.multiple 32 1,
.positive,.positive,.multiple 60 (-1),.negative,.negative,.multiple 2 (-1),.negative,.multiple 4 (-1),.multiple 96 (-1),.multiple 1 (-1),.multiple 95 (-1),.multiple 0 (-1),
.negative,.multiple 87 1,.negative,.multiple 90 1,.multiple 97 1,.multiple 97 1,.multiple 160 1,.multiple 99 1,.negative,.multiple 91 1,.multiple 98 1,.multiple 98 1,
.positive,.multiple 100 1,.positive,.positive,.negative,.positive,.negative,.multiple 92 1,.negative,.multiple 89 1,.multiple 158 (-1),.multiple 93 1,
.negative,.multiple 150 1,.negative,.multiple 157 1,.multiple 161 1,.multiple 161 1,.positive,.multiple 162 1,.negative,.multiple 151 1,.negative,.positive,
.positive,.positive,.negative,.multiple 152 1,.negative,.multiple 153 1,.negative,.multiple 154 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.positive,.positive,.multiple 145 1,.positive,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 143 (-1),.negative,.multiple 53 (-1),.multiple 88 (-1),.negative,.positive,.multiple 83 1,.positive,.multiple 146 1,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 85 (-1),.negative,.multiple 84 (-1),
.multiple 76 (-1),.multiple 76 (-1),.negative,.multiple 13 1,.multiple 63 1,.positive,.multiple 147 1,.positive,.negative,.multiple 148 (-1),.multiple 134 (-1),.multiple 134 (-1),
.negative,.multiple 70 (-1),.multiple 48 (-1),.multiple 48 (-1),.positive,.positive,.multiple 59 (-1),.positive,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 62 1,.negative,.positive,.multiple 6 (-1),.negative,.positive,.multiple 81 (-1),.positive,.multiple 55 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 74 1,.negative,.multiple 77 1,
.positive,.positive,.negative,.multiple 152 1,.multiple 142 (-1),.positive,.multiple 51 (-1),.positive,.negative,.multiple 49 1,.multiple 71 1,.multiple 71 1,
.negative,.multiple 135 1,.positive,.positive,.negative,.multiple 109 (-1),.negative,.multiple 191 (-1),.multiple 10 (-1),.multiple 108 (-1),.multiple 9 (-1),.multiple 107 (-1),
.multiple 52 1,.negative,.multiple 78 1,.negative,.multiple 114 1,.multiple 114 1,.multiple 121 1,.multiple 171 1,.multiple 79 1,.negative,.multiple 115 1,.multiple 115 1,
.positive,.multiple 192 1,.positive,.positive,.multiple 94 1,.multiple 94 (-1),.multiple 80 1,.multiple 165 (-1),.multiple 54 1,.multiple 189 (-1),.multiple 81 1,.multiple 164 (-1),
.multiple 136 1,.negative,.multiple 155 1,.negative,.multiple 173 1,.multiple 173 1,.positive,.multiple 193 1,.multiple 137 1,.multiple 186 (-1),.multiple 156 1,.multiple 157 (-1),
.positive,.positive,.multiple 138 1,.multiple 185 (-1),.multiple 139 1,.multiple 184 (-1),.multiple 140 1,.multiple 183 (-1),.multiple 177 1,.multiple 180 (-1),.positive,.positive,
.multiple 178 1,.multiple 179 (-1),.positive,.positive,.negative,.multiple 109 (-1),.negative,.multiple 191 (-1),.multiple 96 (-1),.multiple 108 (-1),.multiple 95 (-1),.multiple 107 (-1),
.negative,.negative,.negative,.negative,.multiple 166 1,.multiple 166 1,.multiple 188 1,.multiple 190 1,.negative,.negative,.multiple 167 1,.multiple 167 1,
.positive,.multiple 198 1,.positive,.positive,.multiple 8 1,.multiple 8 (-1),.negative,.multiple 113 (-1),.negative,.multiple 170 (-1),.multiple 83 (-1),.multiple 112 (-1),
.multiple 69 (-1),.negative,.multiple 14 1,.negative,.multiple 197 1,.multiple 197 1,.positive,.multiple 200 1,.multiple 68 (-1),.multiple 119 (-1),.multiple 15 1,.multiple 16 (-1),
.positive,.positive,.multiple 67 (-1),.multiple 118 (-1),.multiple 66 (-1),.multiple 117 (-1),.multiple 65 (-1),.multiple 116 (-1),.multiple 19 1,.multiple 22 (-1),.positive,.positive,
.multiple 20 1,.multiple 21 (-1),.positive,.positive,.positive,.positive,.multiple 145 1,.multiple 102 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 61 (-1),.multiple 111 1,.positive,.positive,.multiple 94 1,.multiple 94 (-1),.multiple 158 1,.multiple 90 (-1),.multiple 182 1,.multiple 86 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 64 (-1),.multiple 12 1,.multiple 50 1,.multiple 196 (-1),.multiple 75 1,.multiple 187 (-1),
.positive,.positive,.multiple 138 1,.multiple 185 (-1),.multiple 181 1,.multiple 149 (-1),.multiple 195 1,.multiple 73 (-1),.multiple 47 1,.multiple 199 (-1),.positive,.positive,
.multiple 133 1,.multiple 194 (-1),.positive,.positive,.positive,.positive,.multiple 59 (-1),.multiple 102 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 163 1,.positive,.positive,.multiple 8 1,.multiple 8 (-1),.multiple 17 1,.multiple 7 (-1),.multiple 24 1,.multiple 5 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 76 1,.multiple 76 1,.multiple 141 1,.multiple 150 1,.negative,.multiple 172 (-1),.negative,.multiple 120 (-1),
.positive,.positive,.multiple 67 (-1),.multiple 118 (-1),.multiple 23 1,.multiple 11 (-1),.multiple 123 1,.positive,.negative,.multiple 174 (-1),.positive,.positive,
.multiple 72 (-1),.multiple 122 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_9_1.linear,PascalFifth_9_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 9) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_9_1.nonnegative x hx

#print axioms control

end PascalWiring_9_1
