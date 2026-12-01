import Pascal199Case_21_2

import Pascal199Observable

namespace Pascal199Wiring_21_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-3,-3],![0,1,-3,1],![0,1,-2,0],![0,1,-1,0],![0,1,-1,1],![0,1,0,-2],![0,1,0,-1],![0,1,1,-1],![0,2,-3,2],![0,2,-1,0],![0,2,-1,2],![0,2,0,-1],![0,3,-2,-2],![0,3,-2,3],![0,3,-1,3],![0,3,3,-2],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,0],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,2],![2,-1,-2,3],![2,-1,-1,0],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,0],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,-1,3,-2],![2,-1,4,-2],![2,-1,4,3],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,-2],![2,0,-1,2],![2,0,0,-1],![2,0,1,-2],![2,1,-2,-3],![2,1,-2,0],![2,1,-1,0],![2,1,0,-2],![2,1,0,-1],![2,1,1,-1],![2,2,-2,1],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,-2,-3],![2,3,-2,2],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,4,-2,-3],![2,4,-1,-2],![2,4,0,-1],![2,4,3,-2],![2,5,4,-2],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,1,-1,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,-1,3],![4,1,0,-2],![4,1,0,-1],![4,1,2,-3],![4,1,2,-2],![4,1,2,-1],![4,1,5,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,0,-1],![4,3,-1,1],![4,3,0,-2],![4,3,1,-1],![4,3,2,-2],![4,4,-1,-3],![4,4,-1,2],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,0,-2],![4,5,1,-1],![4,5,3,-1],![4,7,5,-1],![5,2,-1,0],![5,5,2,-1],![6,3,1,-2],![6,3,2,-1],![6,3,3,-2],![6,4,0,-3],![6,4,1,-2],![6,4,3,-2],![6,5,0,-3],![6,5,3,-1],![6,6,1,-2],![6,6,2,-1],![8,5,1,-3],![8,5,2,-2],![8,5,4,-2],![8,7,2,-2],![8,7,3,-1],![10,7,2,-3],![10,7,3,-2],![10,7,5,-1],![10,8,3,-2],![12,9,4,-2],![12,9,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 39 1,.multiple 38 1,.multiple 34 1,.multiple 32 1,.multiple 86 1,.multiple 85 1,.multiple 140 (-1),.negative,
.multiple 109 (-1),.negative,.multiple 33 (-1),.multiple 33 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 44 (-1),.negative,
.positive,.positive,.multiple 92 (-1),.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.negative,.multiple 87 1,.multiple 84 1,
.multiple 132 (-1),.negative,.multiple 108 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 110 (-1),.negative,.multiple 90 (-1),.negative,
.multiple 43 (-1),.negative,.positive,.positive,.multiple 45 (-1),.negative,.multiple 0 (-1),.negative,.multiple 88 (-1),.negative,.positive,.positive,
.multiple 42 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 39 1,.multiple 38 1,.multiple 34 1,.multiple 32 1,
.multiple 86 1,.multiple 85 1,.multiple 133 (-1),.negative,.multiple 109 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 111 (-1),.negative,.multiple 44 (-1),.negative,.multiple 92 (-1),.negative,.multiple 46 (-1),.negative,.multiple 47 (-1),.negative,.multiple 1 (-1),.negative,
.multiple 2 (-1),.negative,.multiple 40 1,.multiple 37 1,.multiple 35 1,.multiple 31 1,.multiple 87 1,.multiple 84 1,.multiple 108 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 45 (-1),.negative,.multiple 41 1,.multiple 36 1,.multiple 88 (-1),.negative,.multiple 42 (-1),.negative,
.positive,.positive,.multiple 20 (-1),.multiple 34 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 53 1,.multiple 78 1,.negative,.negative,
.multiple 104 1,.multiple 107 1,.multiple 60 (-1),.negative,.positive,.negative,.positive,.multiple 6 (-1),.positive,.multiple 5 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 24 1,.multiple 24 1,.multiple 49 1,.multiple 70 1,.negative,.negative,.multiple 63 (-1),.negative,
.multiple 27 (-1),.negative,.multiple 106 1,.multiple 106 1,.multiple 22 (-1),.negative,.positive,.multiple 12 (-1),.multiple 65 (-1),.negative,.multiple 112 1,.multiple 112 1,
.multiple 23 (-1),.negative,.multiple 139 1,.multiple 139 1,.multiple 57 (-1),.multiple 86 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 19 1,.multiple 29 1,.multiple 25 1,.multiple 30 1,.multiple 53 1,.multiple 78 1,
.negative,.negative,.negative,.negative,.multiple 60 (-1),.negative,.multiple 26 (-1),.negative,.multiple 21 (-1),.multiple 48 (-1),.positive,.multiple 6 (-1),
.positive,.multiple 5 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 49 1,.multiple 70 1,
.multiple 103 1,.multiple 105 1,.multiple 114 1,.multiple 124 1,.multiple 22 (-1),.negative,.positive,.multiple 28 1,.multiple 65 (-1),.negative,.multiple 23 (-1),.negative,
.positive,.multiple 89 1,.multiple 63 (-1),.multiple 130 1,.positive,.multiple 133 1,.positive,.multiple 149 1,.positive,.multiple 150 1,.multiple 161 (-1),.negative,
.multiple 155 (-1),.negative,.multiple 136 (-1),.multiple 136 (-1),.multiple 100 (-1),.multiple 135 (-1),.multiple 95 (-1),.multiple 95 (-1),.multiple 66 1,.multiple 93 (-1),.multiple 128 (-1),.negative,
.positive,.multiple 3 (-1),.multiple 142 (-1),.multiple 77 1,.multiple 81 (-1),.multiple 81 1,.multiple 75 (-1),.multiple 127 1,.multiple 59 (-1),.multiple 147 1,.positive,.multiple 154 1,
.multiple 160 (-1),.negative,.multiple 159 (-1),.negative,.multiple 99 (-1),.multiple 99 (-1),.multiple 15 (-1),.multiple 98 (-1),.multiple 157 (-1),.negative,.multiple 152 (-1),.multiple 71 1,
.multiple 145 (-1),.multiple 73 1,.positive,.positive,.multiple 141 (-1),.multiple 123 1,.multiple 117 (-1),.multiple 144 1,.multiple 156 (-1),.multiple 50 1,.multiple 69 1,.multiple 69 1,
.multiple 151 (-1),.multiple 113 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 79 (-1),.multiple 87 (-1),.multiple 124 (-1),.multiple 131 (-1),
.multiple 78 (-1),.multiple 83 (-1),.multiple 122 (-1),.negative,.multiple 4 1,.negative,.multiple 126 1,.multiple 126 1,.positive,.positive,.positive,.positive,
.positive,.positive,.multiple 7 1,.negative,.positive,.positive,.multiple 121 (-1),.negative,.positive,.negative,.multiple 75 (-1),.negative,
.multiple 118 (-1),.negative,.multiple 72 (-1),.multiple 94 (-1),.multiple 68 (-1),.negative,.multiple 11 1,.negative,.positive,.positive,.positive,.positive,
.multiple 67 (-1),.negative,.multiple 64 (-1),.negative,.multiple 13 1,.negative,.positive,.positive,.multiple 62 (-1),.negative,.multiple 58 (-1),.negative,
.multiple 16 1,.negative,.positive,.positive,.multiple 17 1,.negative,.positive,.positive,.positive,.negative,.multiple 114 1,.negative,
.positive,.multiple 91 1,.positive,.multiple 90 1,.positive,.multiple 134 1,.multiple 138 (-1),.negative,.multiple 137 (-1),.negative,.multiple 128 (-1),.multiple 128 (-1),
.multiple 125 (-1),.multiple 80 (-1),.multiple 81 (-1),.multiple 81 (-1),.multiple 52 (-1),.positive,.multiple 10 (-1),.negative,.positive,.positive,.multiple 54 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 97 1,.multiple 102 (-1),.negative,.multiple 101 (-1),.negative,
.multiple 73 (-1),.multiple 73 (-1),.multiple 51 (-1),.positive,.multiple 18 (-1),.negative,.multiple 55 1,.negative,.multiple 74 1,.negative,.positive,.positive,
.multiple 115 1,.negative,.positive,.negative,.multiple 56 1,.negative,.positive,.positive,.multiple 116 1,.negative,.positive,.positive,
.positive,.negative,.multiple 63 (-1),.negative,.positive,.multiple 91 1,.positive,.multiple 90 1,.positive,.multiple 134 1,.multiple 158 (-1),.negative,
.multiple 148 (-1),.negative,.multiple 96 (-1),.multiple 96 (-1),.multiple 14 (-1),.multiple 8 (-1),.multiple 9 (-1),.multiple 9 (-1),.positive,.positive,.multiple 82 (-1),.negative,
.positive,.positive,.multiple 121 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 129 1,
.multiple 153 (-1),.negative,.multiple 146 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 143 (-1),.negative,.multiple 120 (-1),.negative,
.multiple 76 (-1),.negative,.positive,.positive,.multiple 62 (-1),.negative,.positive,.negative,.multiple 119 (-1),.negative,.positive,.positive,
.multiple 61 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_21_2.linear,Pascal199Case_21_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 21) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_21_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_21_2
