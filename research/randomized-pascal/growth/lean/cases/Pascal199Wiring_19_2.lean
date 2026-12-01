import Pascal199Case_19_2

import Pascal199Observable

namespace Pascal199Wiring_19_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-1],![0,0,3,-2],![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,0],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,4,1,-3],![0,4,3,-1],![0,5,2,-3],![0,5,3,-2],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,0],![1,1,1,-2],![1,1,1,-1],![1,2,-1,0],![1,2,2,-1],![2,-4,-2,-3],![2,-3,-2,-3],![2,-3,-2,2],![2,-3,-1,-2],![2,-2,-2,1],![2,-2,0,-1],![2,-2,0,3],![2,-2,1,3],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,0],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,2],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,0],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-2,2],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,2],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,3,-2],![2,1,4,-2],![2,2,-1,0],![2,2,0,-1],![2,2,1,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-2],![2,4,1,-3],![2,4,1,-2],![2,5,2,-2],![2,6,3,-2],![2,7,4,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-2],![3,2,-1,0],![3,2,2,-1],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-2],![4,-1,0,3],![4,-1,2,3],![4,0,-1,1],![4,0,1,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,0],![4,1,0,-2],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,-1,3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,3,-1],![4,2,5,-1],![4,3,0,-2],![4,3,0,-1],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,5,2,-1],![4,8,5,-1],![5,2,-1,0],![5,2,2,-1],![6,1,0,-3],![6,1,1,-2],![6,2,0,-3],![6,2,2,-1],![6,3,1,-2],![6,4,1,-2],![6,4,3,-1],![6,5,2,-1],![6,5,3,-2],![6,6,3,-2],![8,3,2,-2],![8,4,1,-3],![8,4,3,-1],![8,5,2,-2],![8,7,4,-2],![10,5,2,-3],![10,5,3,-2],![10,6,3,-2],![10,8,5,-1],![12,7,4,-2],![12,8,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 38 1,.multiple 37 1,.multiple 28 1,.multiple 26 1,.multiple 67 1,.multiple 66 1,.multiple 150 (-1),.negative,
.multiple 114 (-1),.negative,.multiple 27 (-1),.multiple 27 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 48 (-1),.negative,
.positive,.positive,.multiple 102 (-1),.negative,.positive,.negative,.multiple 10 (-1),.negative,.multiple 16 (-1),.negative,.multiple 68 1,.multiple 65 1,
.multiple 131 (-1),.negative,.multiple 113 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 117 (-1),.negative,.multiple 94 (-1),.negative,
.multiple 47 (-1),.negative,.positive,.positive,.multiple 50 (-1),.negative,.multiple 9 (-1),.negative,.multiple 80 (-1),.negative,.positive,.positive,
.multiple 46 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 38 1,.multiple 37 1,.multiple 28 1,.multiple 26 1,
.multiple 67 1,.multiple 66 1,.multiple 132 (-1),.negative,.multiple 114 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 119 (-1),.negative,.multiple 48 (-1),.negative,.multiple 102 (-1),.negative,.multiple 51 (-1),.negative,.multiple 53 (-1),.negative,.multiple 10 (-1),.negative,
.multiple 16 (-1),.negative,.multiple 39 1,.multiple 36 1,.multiple 29 1,.multiple 25 1,.multiple 68 1,.multiple 65 1,.multiple 113 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 50 (-1),.negative,.multiple 40 1,.multiple 35 1,.multiple 80 (-1),.negative,.multiple 46 (-1),.negative,
.positive,.positive,.multiple 49 (-1),.multiple 28 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 86 1,.multiple 64 1,.negative,.negative,
.multiple 118 1,.multiple 112 1,.negative,.multiple 70 (-1),.negative,.positive,.multiple 5 (-1),.positive,.multiple 3 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 33 1,.multiple 76 1,.multiple 62 1,.negative,.negative,.negative,.multiple 72 (-1),
.negative,.multiple 42 (-1),.multiple 116 1,.multiple 116 1,.negative,.multiple 31 (-1),.multiple 12 (-1),.positive,.negative,.multiple 75 (-1),.multiple 127 1,.multiple 127 1,
.negative,.multiple 32 (-1),.multiple 149 1,.multiple 149 1,.multiple 99 (-1),.multiple 67 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 44 1,.multiple 24 1,.multiple 45 1,.multiple 34 1,.multiple 86 1,.multiple 64 1,
.negative,.negative,.negative,.negative,.negative,.multiple 70 (-1),.negative,.multiple 41 (-1),.multiple 52 (-1),.multiple 30 (-1),.multiple 5 (-1),.positive,
.multiple 3 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 76 1,.multiple 62 1,
.multiple 115 1,.multiple 111 1,.multiple 134 1,.multiple 129 1,.negative,.multiple 31 (-1),.multiple 43 1,.positive,.negative,.multiple 75 (-1),.negative,.multiple 32 (-1),
.negative,.multiple 81 1,.negative,.multiple 120 1,.positive,.multiple 132 1,.multiple 72 1,.multiple 152 1,.positive,.multiple 154 1,.multiple 171 (-1),.negative,
.multiple 163 (-1),.negative,.multiple 126 (-1),.multiple 126 (-1),.multiple 59 (-1),.multiple 122 (-1),.multiple 69 (-1),.multiple 69 (-1),.positive,.multiple 55 (-1),.multiple 138 (-1),.negative,
.positive,.positive,.multiple 158 (-1),.multiple 63 1,.multiple 93 (-1),.multiple 93 1,.multiple 100 (-1),.multiple 130 1,.multiple 104 (-1),.multiple 151 1,.positive,.multiple 161 1,
.multiple 170 (-1),.negative,.multiple 167 (-1),.negative,.multiple 57 (-1),.multiple 57 (-1),.positive,.multiple 54 (-1),.multiple 168 (-1),.negative,.multiple 164 (-1),.multiple 77 1,
.multiple 155 (-1),.multiple 90 1,.positive,.positive,.multiple 156 (-1),.multiple 128 1,.multiple 142 (-1),.multiple 153 1,.multiple 166 (-1),.multiple 83 1,.positive,.positive,
.multiple 162 (-1),.multiple 133 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 79 (-1),.multiple 68 (-1),.multiple 129 (-1),.multiple 121 (-1),
.multiple 64 (-1),.multiple 58 (-1),.multiple 148 (-1),.negative,.multiple 21 (-1),.negative,.multiple 125 1,.multiple 125 1,.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 15 (-1),.negative,.positive,.positive,.multiple 147 (-1),.negative,.multiple 8 (-1),.multiple 8 1,.multiple 100 (-1),.multiple 71 (-1),
.multiple 143 (-1),.multiple 123 (-1),.multiple 78 (-1),.multiple 56 (-1),.multiple 110 (-1),.negative,.multiple 23 (-1),.negative,.positive,.positive,.positive,.positive,
.multiple 109 (-1),.negative,.multiple 108 (-1),.negative,.multiple 19 (-1),.multiple 4 1,.positive,.positive,.multiple 107 (-1),.multiple 74 (-1),.multiple 103 (-1),.multiple 60 (-1),
.multiple 22 (-1),.multiple 2 1,.positive,.positive,.multiple 20 (-1),.multiple 11 1,.positive,.positive,.positive,.negative,.multiple 134 1,.negative,
.positive,.multiple 95 1,.positive,.multiple 94 1,.positive,.multiple 139 1,.multiple 141 (-1),.negative,.multiple 140 (-1),.negative,.multiple 138 (-1),.multiple 138 (-1),
.multiple 137 (-1),.multiple 92 (-1),.multiple 93 (-1),.multiple 93 (-1),.multiple 85 (-1),.positive,.multiple 0 (-1),.negative,.positive,.positive,.multiple 87 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 96 1,.multiple 98 (-1),.negative,.multiple 97 (-1),.negative,
.multiple 90 (-1),.multiple 90 (-1),.multiple 84 (-1),.positive,.multiple 1 (-1),.negative,.multiple 88 1,.negative,.multiple 91 1,.negative,.positive,.positive,
.multiple 135 1,.negative,.positive,.negative,.multiple 89 1,.negative,.positive,.positive,.multiple 136 1,.negative,.positive,.positive,
.negative,.negative,.negative,.negative,.positive,.multiple 95 1,.multiple 72 1,.multiple 94 1,.positive,.multiple 139 1,.multiple 169 (-1),.negative,
.multiple 157 (-1),.negative,.multiple 82 (-1),.multiple 82 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 101 (-1),.negative,
.positive,.positive,.multiple 147 (-1),.negative,.multiple 8 (-1),.multiple 8 1,.multiple 14 (-1),.multiple 7 1,.multiple 18 (-1),.multiple 6 1,.positive,.multiple 144 1,
.multiple 165 (-1),.negative,.multiple 159 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 160 (-1),.negative,.multiple 146 (-1),.negative,
.multiple 105 (-1),.multiple 73 (-1),.positive,.positive,.multiple 107 (-1),.multiple 74 (-1),.multiple 17 (-1),.multiple 13 1,.multiple 145 (-1),.multiple 124 (-1),.positive,.positive,
.multiple 106 (-1),.multiple 61 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_19_2.linear,Pascal199Case_19_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 19) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_19_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_19_2
