import Pascal199Case_17_2

import Pascal199Observable

namespace Pascal199Wiring_17_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,1,-2],![0,2,-1,-1],![0,2,1,-1],![0,3,-2,0],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-1],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,-1,-1],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,2,-1],![1,2,-1,-1],![2,-1,-5,-3],![2,-1,-5,-2],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-3,-1],![2,-1,-2,-5],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,-1,1],![2,-1,0,0],![2,-1,0,1],![2,-1,1,1],![2,-1,2,1],![2,-1,2,2],![2,-1,3,1],![2,-1,4,1],![2,0,-5,-4],![2,0,-3,-2],![2,0,-3,-1],![2,0,-1,-4],![2,0,-1,-3],![2,0,-1,-2],![2,0,-1,1],![2,0,1,-1],![2,1,-3,-3],![2,1,-2,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,1],![2,1,0,-3],![2,1,0,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,2,-1],![2,3,-1,1],![2,3,1,-1],![2,3,2,-1],![2,4,-1,1],![2,5,-1,1],![3,0,-2,-2],![3,0,-1,-1],![3,1,-2,-2],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,-1],![4,1,-3,-1],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,0,-1],![4,1,1,-1],![4,2,-3,-3],![4,2,-1,-1],![4,2,0,-3],![4,3,-1,-2],![4,3,-1,1],![4,3,0,-1],![4,3,1,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,3,-2,-2],![6,3,-2,0],![6,3,0,-2],![6,3,0,-1],![6,4,-1,-2],![6,4,-1,1],![6,4,1,-2],![6,4,1,-1],![6,5,1,-1],![6,5,2,-1],![8,5,-1,1],![8,5,0,-1],![8,5,1,-2],![8,5,1,-1],![8,6,1,-1],![10,7,1,-1],![10,7,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 26 (-1),.multiple 38 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 77 1,.multiple 84 1,.negative,.negative,
.multiple 96 1,.multiple 99 1,.multiple 79 (-1),.negative,.positive,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 30 1,.multiple 30 1,.multiple 76 1,.multiple 82 1,.negative,.negative,.multiple 80 (-1),.negative,
.multiple 34 (-1),.negative,.multiple 98 1,.multiple 98 1,.multiple 28 (-1),.negative,.positive,.multiple 2 (-1),.multiple 81 (-1),.negative,.multiple 118 1,.multiple 118 1,
.multiple 29 (-1),.negative,.multiple 122 1,.multiple 122 1,.multiple 78 (-1),.multiple 85 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 36 1,.multiple 31 1,.multiple 37 1,.multiple 77 1,.multiple 84 1,
.negative,.negative,.negative,.negative,.multiple 79 (-1),.negative,.multiple 33 (-1),.negative,.multiple 27 (-1),.multiple 39 (-1),.positive,.multiple 1 (-1),
.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 76 1,.multiple 82 1,
.multiple 95 1,.multiple 97 1,.multiple 119 1,.multiple 120 1,.multiple 28 (-1),.negative,.positive,.multiple 35 1,.multiple 81 (-1),.negative,.multiple 29 (-1),.negative,
.positive,.negative,.multiple 15 (-1),.negative,.positive,.multiple 32 1,.positive,.multiple 26 1,.positive,.multiple 78 1,.multiple 121 (-1),.negative,
.multiple 94 (-1),.negative,.multiple 40 (-1),.multiple 40 (-1),.multiple 9 (-1),.multiple 3 (-1),.multiple 5 (-1),.multiple 5 (-1),.multiple 56 1,.positive,.multiple 24 (-1),.negative,
.positive,.positive,.multiple 52 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 70 1,
.multiple 103 (-1),.negative,.multiple 93 (-1),.negative,.multiple 21 1,.multiple 21 1,.multiple 58 1,.positive,.multiple 91 (-1),.negative,.multiple 48 (-1),.negative,
.multiple 18 (-1),.negative,.positive,.positive,.multiple 13 (-1),.negative,.positive,.negative,.multiple 44 (-1),.negative,.positive,.positive,
.multiple 12 (-1),.negative,.positive,.positive,.multiple 54 (-1),.negative,.positive,.negative,.positive,.multiple 32 1,.positive,.multiple 26 1,
.positive,.multiple 78 1,.multiple 112 (-1),.negative,.multiple 94 (-1),.negative,.multiple 16 1,.positive,.multiple 20 1,.positive,.multiple 56 1,.positive,
.multiple 92 (-1),.negative,.multiple 24 (-1),.negative,.multiple 52 (-1),.negative,.multiple 19 (-1),.negative,.multiple 14 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 23 1,.positive,.multiple 22 1,.positive,.multiple 70 1,.multiple 93 (-1),.negative,.multiple 58 1,.positive,
.positive,.positive,.positive,.positive,.multiple 13 (-1),.negative,.positive,.multiple 17 1,.multiple 44 (-1),.negative,.multiple 12 (-1),.negative,
.positive,.positive,.multiple 48 (-1),.multiple 120 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 49 1,.multiple 88 (-1),.negative,.negative,
.multiple 107 1,.multiple 8 (-1),.multiple 126 (-1),.multiple 74 1,.multiple 75 (-1),.multiple 75 1,.multiple 66 (-1),.multiple 117 1,.multiple 47 (-1),.multiple 132 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 136 (-1),.multiple 64 1,
.multiple 130 (-1),.multiple 65 1,.multiple 67 1,.multiple 67 1,.multiple 125 (-1),.multiple 113 1,.multiple 106 (-1),.multiple 129 1,.multiple 139 (-1),.multiple 46 1,.multiple 51 1,.multiple 51 1,
.multiple 135 (-1),.multiple 105 1,.multiple 108 1,.multiple 108 1,.multiple 71 (-1),.negative,.multiple 123 (-1),.negative,.multiple 70 (-1),.multiple 83 (-1),.multiple 111 (-1),.multiple 119 (-1),
.multiple 69 (-1),.multiple 77 (-1),.negative,.negative,.multiple 4 1,.negative,.multiple 114 1,.multiple 114 1,.multiple 127 1,.multiple 131 1,.multiple 116 1,.multiple 116 1,
.multiple 134 1,.positive,.positive,.negative,.positive,.positive,.multiple 104 (-1),.negative,.positive,.negative,.multiple 62 (-1),.negative,
.multiple 100 (-1),.negative,.multiple 61 (-1),.multiple 87 (-1),.multiple 53 (-1),.negative,.multiple 10 1,.negative,.multiple 137 1,.multiple 137 1,.multiple 138 1,.positive,
.multiple 50 (-1),.negative,.multiple 45 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 43 (-1),.negative,.multiple 41 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,
.positive,.positive,.positive,.multiple 80 1,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.multiple 73 (-1),.negative,.negative,.multiple 55 (-1),.positive,.multiple 6 (-1),.negative,.positive,.positive,.multiple 57 1,.negative,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 86 1,.multiple 90 (-1),.negative,.multiple 89 (-1),.negative,
.multiple 67 (-1),.multiple 67 (-1),.multiple 53 (-1),.positive,.multiple 11 (-1),.negative,.multiple 59 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.negative,.multiple 60 1,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.positive,.negative,.multiple 48 (-1),.negative,.positive,.positive,.positive,.multiple 80 1,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.multiple 7 (-1),.negative,.negative,.multiple 109 1,.positive,.multiple 72 (-1),.negative,
.positive,.positive,.multiple 104 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 115 1,
.multiple 133 (-1),.negative,.multiple 128 (-1),.negative,.multiple 68 1,.multiple 68 1,.multiple 110 1,.positive,.multiple 124 (-1),.negative,.multiple 102 (-1),.negative,
.multiple 63 (-1),.negative,.positive,.positive,.multiple 43 (-1),.negative,.positive,.negative,.multiple 101 (-1),.negative,.positive,.positive,
.multiple 42 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_17_2.linear,Pascal199Case_17_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 17) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_17_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_17_2
