import Pascal199Case_16_2

import Pascal199Observable

namespace Pascal199Wiring_16_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,1,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,-1,-1],![1,0,0,-3],![1,0,0,-2],![1,1,-2,-2],![1,1,-1,-1],![1,1,1,-2],![1,2,-1,-1],![1,2,2,-1],![2,-4,-1,1],![2,-3,-5,-4],![2,-3,-1,1],![2,-3,0,1],![2,-2,-5,-3],![2,-2,-5,-2],![2,-2,-3,-3],![2,-2,-1,1],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,0,1],![2,-1,1,1],![2,-1,2,1],![2,0,-3,-3],![2,0,-3,-1],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-5],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-4],![2,1,-1,-3],![2,1,-1,-2],![2,1,-1,1],![2,1,0,-3],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,-1,1],![2,2,2,-1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,1,-2],![3,1,1,-1],![3,2,-1,-1],![3,2,2,-1],![4,-1,-4,-3],![4,-1,-4,-1],![4,-1,-3,-3],![4,-1,1,2],![4,-1,2,2],![4,0,-3,-1],![4,0,-1,-2],![4,0,-1,1],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-1],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,4,1,-1],![5,2,-1,-1],![5,2,2,-1],![6,1,-2,-2],![6,1,-2,0],![6,1,-1,-2],![6,1,-1,1],![6,2,1,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![8,2,-1,1],![8,3,0,-1],![8,3,1,-1],![8,4,1,-2],![8,4,1,-1],![10,4,1,-1],![10,5,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 14 (-1),.multiple 39 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 55 1,.multiple 84 1,.negative,.negative,
.multiple 93 1,.multiple 98 1,.multiple 57 (-1),.negative,.positive,.negative,.positive,.multiple 8 (-1),.positive,.multiple 7 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 23 1,.multiple 23 1,.multiple 54 1,.multiple 69 1,.negative,.negative,.multiple 58 (-1),.negative,
.multiple 27 (-1),.negative,.multiple 96 1,.multiple 96 1,.multiple 16 (-1),.negative,.positive,.multiple 11 (-1),.multiple 59 (-1),.negative,.multiple 111 1,.multiple 111 1,
.multiple 17 (-1),.negative,.multiple 123 1,.multiple 123 1,.multiple 56 (-1),.multiple 88 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 13 1,.multiple 35 1,.multiple 24 1,.multiple 36 1,.multiple 55 1,.multiple 84 1,
.negative,.negative,.negative,.negative,.multiple 57 (-1),.negative,.multiple 26 (-1),.negative,.multiple 15 (-1),.multiple 41 (-1),.positive,.multiple 8 (-1),
.positive,.multiple 7 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 54 1,.multiple 69 1,
.multiple 92 1,.multiple 95 1,.multiple 112 1,.multiple 119 1,.multiple 16 (-1),.negative,.positive,.multiple 28 1,.multiple 59 (-1),.negative,.multiple 17 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 29 1,.multiple 25 1,.multiple 19 1,.multiple 14 1,.multiple 60 1,.multiple 56 1,.multiple 122 (-1),.negative,
.multiple 91 (-1),.negative,.multiple 18 (-1),.multiple 18 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 34 (-1),.negative,
.positive,.positive,.multiple 86 (-1),.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 9 (-1),.negative,.multiple 62 1,.multiple 53 1,
.multiple 107 (-1),.negative,.multiple 90 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 94 (-1),.negative,.multiple 74 (-1),.negative,
.multiple 33 (-1),.negative,.positive,.positive,.multiple 37 (-1),.negative,.multiple 1 (-1),.negative,.multiple 64 (-1),.negative,.positive,.positive,
.multiple 32 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 29 1,.multiple 25 1,.multiple 19 1,.multiple 14 1,
.multiple 60 1,.multiple 56 1,.multiple 109 (-1),.negative,.multiple 91 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 97 (-1),.negative,.multiple 34 (-1),.negative,.multiple 86 (-1),.negative,.multiple 38 (-1),.negative,.multiple 40 (-1),.negative,.multiple 4 (-1),.negative,
.multiple 9 (-1),.negative,.multiple 30 1,.multiple 22 1,.multiple 20 1,.multiple 12 1,.multiple 62 1,.multiple 53 1,.multiple 90 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 37 (-1),.negative,.multiple 31 1,.multiple 21 1,.multiple 64 (-1),.negative,.multiple 32 (-1),.negative,
.positive,.positive,.multiple 74 (-1),.multiple 119 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 75 1,.multiple 85 (-1),.negative,.negative,
.multiple 115 1,.multiple 0 (-1),.multiple 130 (-1),.multiple 82 1,.multiple 83 (-1),.multiple 83 1,.multiple 80 (-1),.multiple 118 1,.multiple 73 (-1),.multiple 133 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 138 (-1),.multiple 78 1,
.multiple 132 (-1),.multiple 79 1,.multiple 81 1,.multiple 81 1,.multiple 129 (-1),.multiple 117 1,.multiple 114 (-1),.multiple 131 1,.multiple 140 (-1),.multiple 72 1,.multiple 77 1,.multiple 77 1,
.multiple 137 (-1),.multiple 113 1,.multiple 116 1,.multiple 116 1,.multiple 66 (-1),.negative,.multiple 124 (-1),.negative,.multiple 53 (-1),.multiple 70 (-1),.multiple 101 (-1),.multiple 112 (-1),
.multiple 48 (-1),.multiple 55 (-1),.negative,.negative,.negative,.negative,.multiple 105 1,.multiple 105 1,.multiple 126 1,.multiple 128 1,.multiple 110 1,.multiple 110 1,
.multiple 135 1,.positive,.positive,.negative,.positive,.positive,.multiple 108 (-1),.negative,.positive,.negative,.multiple 51 (-1),.negative,
.multiple 99 (-1),.negative,.multiple 43 (-1),.multiple 71 (-1),.multiple 87 (-1),.negative,.multiple 5 (-1),.negative,.multiple 136 1,.multiple 136 1,.multiple 139 1,.positive,
.multiple 76 (-1),.negative,.multiple 65 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 50 (-1),.negative,.multiple 46 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.negative,.multiple 103 1,.negative,
.positive,.positive,.positive,.multiple 58 1,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 102 (-1),.multiple 49 (-1),.multiple 61 (-1),.multiple 61 (-1),.multiple 45 (-1),.positive,.positive,.negative,.positive,.positive,.multiple 63 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 68 1,.multiple 87 (-1),.negative,.multiple 81 (-1),.negative,
.multiple 44 (-1),.multiple 44 (-1),.multiple 42 (-1),.positive,.multiple 2 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.positive,.negative,.multiple 74 (-1),.negative,.positive,.positive,.positive,.multiple 58 1,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 3 1,.multiple 10 1,.multiple 6 1,.multiple 6 1,.multiple 120 1,.positive,.multiple 67 (-1),.negative,
.positive,.positive,.multiple 108 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 106 1,
.multiple 134 (-1),.negative,.multiple 127 (-1),.negative,.multiple 89 1,.multiple 89 1,.multiple 121 1,.positive,.multiple 125 (-1),.negative,.multiple 104 (-1),.negative,
.multiple 52 (-1),.negative,.positive,.positive,.multiple 50 (-1),.negative,.positive,.negative,.multiple 100 (-1),.negative,.positive,.positive,
.multiple 47 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_16_2.linear,Pascal199Case_16_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 16) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_16_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_16_2
