import PascalFifth_3_1

import PascalOneFifth

namespace PascalWiring_3_1

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,1],![0,1,0,-1],![0,1,1,-3],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,0],![0,2,-1,2],![0,2,0,-1],![0,2,2,-1],![0,3,1,-2],![0,3,3,-2],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,-2],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-2,3],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-4],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,2],![2,0,-1,4],![2,0,0,-3],![2,0,1,-4],![2,0,1,-2],![2,0,2,-1],![2,0,3,-1],![2,1,-2,-6],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,1],![2,1,-1,-5],![2,1,-1,-4],![2,1,-1,-1],![2,1,-1,1],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,2,-1],![2,1,3,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,3,2,-1],![2,4,1,-2],![2,4,2,-1],![2,4,3,-2],![2,5,2,-2],![2,5,3,-1],![2,5,4,-1],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,-1],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,1],![4,1,-1,2],![4,1,-1,3],![4,1,-1,4],![4,1,0,-1],![4,1,1,-2],![4,1,2,-3],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-6],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,2],![4,2,0,-5],![4,2,0,-3],![4,2,0,-1],![4,2,1,-4],![4,2,1,-2],![4,2,2,-1],![4,2,3,-2],![4,2,4,-1],![4,3,0,-1],![4,3,1,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,2,-1],![4,5,3,-1],![4,6,3,-1],![4,6,4,-1],![4,7,4,-1],![4,7,5,-1],![5,2,2,-1],![5,5,2,-1],![6,3,0,-5],![6,3,0,-4],![6,3,0,-2],![6,3,0,-1],![6,3,1,-4],![6,3,1,-3],![6,3,1,-2],![6,3,1,-1],![6,3,2,-3],![6,3,3,-2],![6,3,4,-1],![6,3,5,-1],![6,4,1,-2],![6,4,2,-1],![6,4,3,-2],![6,5,2,-1],![6,5,3,-1],![8,5,2,-2],![8,5,3,-1],![8,5,4,-1],![8,6,3,-1],![8,6,4,-1],![10,7,4,-1],![10,7,5,-1]]

def wires : List Source := [
.negative,.positive,.negative,.multiple 20 (-1),.multiple 36 1,.positive,.multiple 101 1,.positive,.negative,.multiple 163 (-1),.negative,.multiple 147 (-1),
.multiple 38 (-1),.multiple 38 (-1),.multiple 8 (-1),.multiple 14 (-1),.negative,.multiple 114 (-1),.multiple 9 (-1),.multiple 9 (-1),.positive,.multiple 51 1,.positive,.positive,
.negative,.positive,.negative,.positive,.negative,.positive,.multiple 88 1,.positive,.negative,.multiple 131 (-1),.negative,.multiple 113 (-1),
.multiple 24 1,.multiple 24 1,.positive,.multiple 52 1,.negative,.multiple 49 (-1),.negative,.multiple 23 (-1),.positive,.positive,.negative,.multiple 18 (-1),
.negative,.positive,.multiple 22 1,.positive,.negative,.multiple 48 (-1),.positive,.positive,.negative,.multiple 17 (-1),.positive,.positive,
.negative,.positive,.multiple 36 1,.positive,.multiple 35 1,.positive,.multiple 101 1,.positive,.negative,.multiple 147 (-1),.negative,.multiple 115 (-1),
.positive,.multiple 21 1,.positive,.multiple 51 1,.negative,.multiple 112 (-1),.negative,.multiple 50 (-1),.negative,.multiple 19 (-1),.negative,.positive,
.negative,.positive,.multiple 25 1,.positive,.multiple 88 1,.positive,.negative,.multiple 131 (-1),.negative,.multiple 113 (-1),.positive,.multiple 52 1,
.positive,.positive,.positive,.positive,.negative,.multiple 18 (-1),.negative,.positive,.multiple 22 1,.positive,.multiple 73 1,.positive,
.negative,.multiple 48 (-1),.positive,.positive,.multiple 27 (-1),.multiple 35 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 94 1,.multiple 99 1,
.multiple 117 1,.multiple 120 1,.positive,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 31 1,.multiple 31 1,.multiple 93 1,.multiple 98 1,.multiple 96 (-1),.negative,.multiple 32 (-1),.negative,.multiple 119 1,.multiple 119 1,
.multiple 29 (-1),.negative,.positive,.multiple 2 (-1),.positive,.multiple 33 1,.multiple 97 (-1),.negative,.multiple 154 1,.multiple 154 1,.multiple 30 (-1),.negative,
.multiple 164 1,.multiple 164 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 26 1,.multiple 34 1,.multiple 94 1,.multiple 99 1,.negative,.negative,.multiple 95 (-1),.negative,.multiple 28 (-1),.multiple 37 (-1),
.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 93 1,.multiple 98 1,.multiple 116 1,.multiple 118 1,.multiple 155 1,.multiple 156 1,.multiple 29 (-1),.negative,.positive,.multiple 2 (-1),.positive,.multiple 33 1,
.positive,.positive,.multiple 97 (-1),.negative,.negative,.multiple 9 (-1),.negative,.multiple 16 (-1),.multiple 100 (-1),.multiple 8 (-1),.multiple 99 (-1),.multiple 7 (-1),
.negative,.multiple 45 1,.negative,.multiple 69 1,.multiple 104 1,.multiple 104 1,.multiple 158 1,.multiple 108 1,.negative,.multiple 70 1,.multiple 105 1,.multiple 105 1,
.positive,.multiple 111 1,.positive,.positive,.negative,.positive,.negative,.multiple 71 1,.negative,.multiple 47 1,.multiple 151 (-1),.multiple 72 1,
.negative,.multiple 125 1,.negative,.multiple 144 1,.multiple 160 1,.multiple 160 1,.positive,.multiple 162 1,.negative,.multiple 126 1,.negative,.positive,
.positive,.positive,.negative,.multiple 127 1,.negative,.multiple 128 1,.negative,.multiple 129 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.positive,.positive,.multiple 155 1,.positive,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 150 (-1),.negative,.multiple 79 (-1),.multiple 46 (-1),.multiple 6 1,.multiple 6 (-1),.multiple 103 1,.positive,.multiple 157 1,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 110 (-1),.negative,.multiple 107 (-1),
.multiple 67 (-1),.multiple 67 (-1),.multiple 10 1,.multiple 15 (-1),.multiple 106 1,.multiple 60 1,.multiple 159 1,.positive,.negative,.multiple 161 (-1),.multiple 122 (-1),.multiple 122 (-1),
.multiple 63 (-1),.multiple 109 (-1),.multiple 40 (-1),.multiple 40 (-1),.positive,.positive,.multiple 96 (-1),.positive,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 54 (-1),.positive,.positive,.negative,.positive,.multiple 85 (-1),.positive,.multiple 81 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 11 1,.multiple 59 (-1),.negative,.multiple 43 1,.negative,.multiple 68 1,
.positive,.positive,.negative,.multiple 127 1,.multiple 141 (-1),.positive,.multiple 65 (-1),.positive,.negative,.multiple 41 1,.positive,.positive,
.negative,.multiple 123 1,.positive,.positive,.negative,.multiple 89 (-1),.negative,.multiple 174 (-1),.multiple 1 (-1),.multiple 88 (-1),.multiple 0 (-1),.multiple 87 (-1),
.multiple 78 1,.negative,.multiple 82 1,.negative,.multiple 90 1,.multiple 90 1,.multiple 92 1,.multiple 148 1,.multiple 83 1,.negative,.multiple 91 1,.multiple 91 1,
.positive,.multiple 175 1,.positive,.positive,.multiple 86 1,.multiple 86 (-1),.multiple 84 1,.multiple 146 (-1),.multiple 80 1,.multiple 173 (-1),.multiple 85 1,.multiple 145 (-1),
.multiple 135 1,.negative,.multiple 142 1,.negative,.multiple 149 1,.multiple 149 1,.positive,.multiple 176 1,.multiple 136 1,.multiple 172 (-1),.multiple 143 1,.multiple 144 (-1),
.positive,.positive,.multiple 137 1,.multiple 171 (-1),.multiple 138 1,.multiple 170 (-1),.multiple 139 1,.multiple 169 (-1),.multiple 165 1,.multiple 168 (-1),.positive,.positive,
.multiple 166 1,.multiple 167 (-1),.positive,.positive,.negative,.multiple 89 (-1),.negative,.multiple 174 (-1),.multiple 100 (-1),.multiple 88 (-1),.multiple 99 (-1),.multiple 87 (-1),
.negative,.negative,.negative,.negative,.multiple 152 1,.multiple 152 1,.multiple 181 1,.multiple 179 1,.negative,.negative,.multiple 153 1,.multiple 153 1,
.positive,.multiple 184 1,.positive,.positive,.negative,.positive,.negative,.multiple 75 (-1),.negative,.multiple 132 (-1),.multiple 103 (-1),.multiple 74 (-1),
.negative,.multiple 59 (-1),.negative,.multiple 13 1,.multiple 186 1,.multiple 186 1,.positive,.multiple 188 1,.negative,.multiple 58 (-1),.negative,.positive,
.positive,.positive,.negative,.multiple 57 (-1),.negative,.multiple 56 (-1),.negative,.multiple 55 (-1),.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.positive,.positive,.multiple 155 1,.multiple 49 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 102 (-1),.multiple 53 1,.multiple 3 (-1),.positive,.multiple 86 1,.multiple 86 (-1),.multiple 151 1,.multiple 69 (-1),.multiple 180 1,.multiple 44 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 64 1,.multiple 183 (-1),.multiple 66 1,.multiple 178 (-1),
.positive,.positive,.multiple 137 1,.multiple 171 (-1),.multiple 177 1,.multiple 124 (-1),.multiple 185 1,.multiple 42 (-1),.multiple 39 1,.multiple 187 (-1),.multiple 62 1,.multiple 62 1,
.multiple 121 1,.multiple 182 (-1),.positive,.positive,.positive,.positive,.multiple 96 (-1),.multiple 49 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 130 1,.positive,.positive,.negative,.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 67 1,.multiple 67 1,.multiple 140 1,.multiple 125 1,.negative,.multiple 133 (-1),.negative,.multiple 76 (-1),
.positive,.positive,.negative,.multiple 57 (-1),.multiple 12 (-1),.positive,.multiple 77 1,.positive,.negative,.multiple 134 (-1),.positive,.positive,
.negative,.multiple 61 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_3_1.linear,PascalFifth_3_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 3) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_3_1.nonnegative x hx

#print axioms control

end PascalWiring_3_1
