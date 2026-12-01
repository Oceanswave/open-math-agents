import Pascal199Case_5_2

import Pascal199Observable

namespace Pascal199Wiring_5_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,0,-4],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,0,0,-2],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-2,-3],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,1,4],![2,-1,1,5],![2,-1,1,6],![2,-1,2,1],![2,-1,2,4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,1],![2,0,0,-3],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,1],![2,1,-1,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,1,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-4],![2,3,1,-2],![2,4,1,-3],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,5,2,-2],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,2],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,2,-3],![4,4,2,-1],![4,5,2,-3],![4,5,2,-1],![4,6,3,-1],![4,7,4,-1],![5,2,2,-1],![5,5,2,-1],![6,3,1,-2],![6,3,2,-1],![6,4,1,-2],![6,4,2,-1],![6,4,3,-1],![6,5,2,-1],![6,5,3,-2],![6,6,3,-2],![8,5,2,-2],![8,6,3,-1],![8,6,4,-1],![8,7,4,-1],![10,7,4,-1],![10,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 49 (-1),.multiple 25 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 85 1,.multiple 59 1,.negative,.negative,
.multiple 109 1,.multiple 106 1,.negative,.multiple 61 (-1),.negative,.positive,.multiple 10 (-1),.positive,.multiple 9 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 29 1,.multiple 29 1,.multiple 79 1,.multiple 58 1,.negative,.negative,.negative,.multiple 62 (-1),
.negative,.multiple 32 (-1),.multiple 108 1,.multiple 108 1,.negative,.multiple 27 (-1),.multiple 17 (-1),.positive,.negative,.multiple 63 (-1),.multiple 119 1,.multiple 119 1,
.negative,.multiple 28 (-1),.multiple 136 1,.multiple 136 1,.multiple 96 (-1),.multiple 60 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 34 1,.multiple 24 1,.multiple 35 1,.multiple 30 1,.multiple 85 1,.multiple 59 1,
.negative,.negative,.negative,.negative,.negative,.multiple 61 (-1),.negative,.multiple 31 (-1),.multiple 52 (-1),.multiple 26 (-1),.multiple 10 (-1),.positive,
.multiple 9 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 79 1,.multiple 58 1,
.multiple 107 1,.multiple 105 1,.multiple 125 1,.multiple 120 1,.negative,.multiple 27 (-1),.multiple 33 1,.positive,.negative,.multiple 63 (-1),.negative,.multiple 28 (-1),
.positive,.negative,.multiple 39 (-1),.negative,.positive,.multiple 50 1,.positive,.multiple 49 1,.positive,.multiple 96 1,.multiple 137 (-1),.negative,
.multiple 113 (-1),.negative,.multiple 51 (-1),.multiple 51 (-1),.multiple 2 (-1),.multiple 0 (-1),.multiple 1 (-1),.multiple 1 (-1),.multiple 91 1,.positive,.multiple 48 (-1),.negative,
.positive,.positive,.multiple 89 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 94 1,
.multiple 129 (-1),.negative,.multiple 112 (-1),.negative,.multiple 45 1,.multiple 45 1,.multiple 92 1,.positive,.multiple 110 (-1),.negative,.multiple 88 (-1),.negative,
.multiple 42 (-1),.negative,.positive,.positive,.multiple 37 (-1),.negative,.positive,.negative,.multiple 87 (-1),.negative,.positive,.positive,
.multiple 36 (-1),.negative,.positive,.positive,.multiple 90 (-1),.negative,.positive,.negative,.positive,.multiple 50 1,.positive,.multiple 49 1,
.positive,.multiple 96 1,.multiple 131 (-1),.negative,.multiple 113 (-1),.negative,.multiple 40 1,.positive,.multiple 44 1,.positive,.multiple 91 1,.positive,
.multiple 111 (-1),.negative,.multiple 48 (-1),.negative,.multiple 89 (-1),.negative,.multiple 43 (-1),.negative,.multiple 38 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 47 1,.positive,.multiple 46 1,.positive,.multiple 94 1,.multiple 112 (-1),.negative,.multiple 92 1,.positive,
.positive,.positive,.positive,.positive,.multiple 37 (-1),.negative,.positive,.multiple 41 1,.multiple 87 (-1),.negative,.multiple 36 (-1),.negative,
.positive,.positive,.multiple 88 (-1),.multiple 120 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 97 1,.multiple 64 (-1),.negative,.negative,
.positive,.positive,.multiple 143 (-1),.multiple 56 1,.multiple 84 (-1),.multiple 84 1,.multiple 83 (-1),.multiple 124 1,.multiple 81 (-1),.multiple 139 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 12 1,.multiple 66 (-1),.negative,.negative,.multiple 147 (-1),.multiple 55 1,
.multiple 141 (-1),.multiple 75 1,.positive,.positive,.multiple 140 (-1),.multiple 116 1,.multiple 121 (-1),.multiple 138 1,.multiple 150 (-1),.multiple 53 1,.positive,.positive,
.multiple 146 (-1),.multiple 114 1,.positive,.positive,.multiple 95 (-1),.negative,.multiple 145 (-1),.negative,.multiple 94 (-1),.multiple 86 (-1),.multiple 130 (-1),.multiple 125 (-1),
.multiple 93 (-1),.multiple 85 (-1),.negative,.negative,.negative,.multiple 6 1,.multiple 127 1,.multiple 127 1,.multiple 144 1,.multiple 142 1,.multiple 128 1,.multiple 128 1,
.multiple 149 1,.positive,.negative,.multiple 7 1,.positive,.positive,.multiple 133 (-1),.negative,.multiple 8 (-1),.multiple 8 1,.multiple 99 (-1),.negative,
.multiple 132 (-1),.negative,.multiple 98 (-1),.multiple 80 (-1),.negative,.multiple 71 (-1),.negative,.multiple 13 1,.multiple 148 1,.multiple 148 1,.multiple 151 1,.positive,
.negative,.multiple 70 (-1),.multiple 102 (-1),.multiple 69 (-1),.multiple 15 (-1),.multiple 14 1,.positive,.positive,.multiple 101 (-1),.multiple 68 (-1),.multiple 100 (-1),.multiple 67 (-1),
.multiple 21 (-1),.multiple 18 1,.positive,.positive,.multiple 20 (-1),.multiple 19 1,.positive,.positive,.positive,.positive,.positive,.multiple 62 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.multiple 65 1,.negative,.negative,.multiple 4 (-1),.positive,.multiple 82 1,.negative,
.positive,.negative,.positive,.multiple 78 (-1),.positive,.multiple 57 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 74 1,.negative,.multiple 77 1,.negative,.positive,.positive,
.multiple 123 1,.negative,.positive,.multiple 118 (-1),.multiple 54 1,.negative,.multiple 72 1,.multiple 72 1,.multiple 115 1,.negative,.positive,.positive,
.positive,.positive,.multiple 88 (-1),.multiple 62 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 126 1,.positive,.negative,.negative,
.positive,.positive,.multiple 133 (-1),.negative,.multiple 8 (-1),.multiple 8 1,.multiple 5 (-1),.multiple 16 1,.multiple 3 (-1),.multiple 23 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 76 1,.multiple 76 1,.multiple 122 1,.multiple 117 1,.negative,.negative,.multiple 134 (-1),.negative,
.multiple 103 (-1),.negative,.positive,.positive,.multiple 101 (-1),.multiple 68 (-1),.multiple 11 (-1),.multiple 22 1,.multiple 135 (-1),.negative,.positive,.positive,
.multiple 104 (-1),.multiple 73 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_5_2.linear,Pascal199Case_5_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 5) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_5_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_5_2
