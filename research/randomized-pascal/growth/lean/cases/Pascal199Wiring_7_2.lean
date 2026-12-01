import Pascal199Case_7_2

import Pascal199Observable

namespace Pascal199Wiring_7_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,1,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,-1,-1],![1,0,0,-3],![1,0,0,-2],![1,1,-2,-2],![1,1,-1,-1],![1,1,1,-2],![1,2,-1,-1],![1,2,2,-1],![2,-4,-1,1],![2,-3,-5,-4],![2,-3,-1,1],![2,-3,0,1],![2,-2,-5,-3],![2,-2,-5,-2],![2,-2,-3,-3],![2,-2,-1,1],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,0,1],![2,-1,1,1],![2,-1,2,1],![2,0,-3,-3],![2,0,-3,-1],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-5],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-4],![2,1,-1,-3],![2,1,-1,-2],![2,1,-1,1],![2,1,0,-3],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,-1,1],![2,2,2,-1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,1,-2],![3,1,1,-1],![3,2,-1,-1],![3,2,2,-1],![4,-1,-4,-3],![4,-1,-4,-1],![4,-1,-3,-3],![4,-1,1,2],![4,-1,2,2],![4,0,-3,-1],![4,0,-1,-2],![4,0,-1,1],![4,1,-2,-2],![4,1,-2,-1],![4,1,-1,-1],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,4,1,-1],![5,2,-1,-1],![5,2,2,-1],![6,1,-2,-2],![6,1,-2,0],![6,1,-1,-2],![6,1,-1,1],![6,2,1,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![8,2,-1,1],![8,3,0,-1],![8,3,1,-1],![8,4,1,-2],![8,4,1,-1],![10,4,1,-1],![10,5,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 29 1,.multiple 14 1,.multiple 19 1,.multiple 56 1,.multiple 60 1,.negative,.multiple 122 (-1),
.negative,.multiple 91 (-1),.multiple 18 (-1),.multiple 18 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 34 (-1),
.positive,.positive,.negative,.multiple 86 (-1),.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 9 (-1),.multiple 53 1,.multiple 62 1,
.negative,.multiple 107 (-1),.negative,.multiple 90 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 94 (-1),.negative,.multiple 74 (-1),
.negative,.multiple 33 (-1),.positive,.positive,.negative,.multiple 37 (-1),.negative,.multiple 1 (-1),.negative,.multiple 64 (-1),.positive,.positive,
.negative,.multiple 32 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 29 1,.multiple 14 1,.multiple 19 1,
.multiple 56 1,.multiple 60 1,.negative,.multiple 109 (-1),.negative,.multiple 91 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 97 (-1),.negative,.multiple 34 (-1),.negative,.multiple 86 (-1),.negative,.multiple 38 (-1),.negative,.multiple 40 (-1),.negative,.multiple 4 (-1),
.negative,.multiple 9 (-1),.multiple 22 1,.multiple 30 1,.multiple 12 1,.multiple 20 1,.multiple 53 1,.multiple 62 1,.negative,.multiple 90 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 37 (-1),.multiple 21 1,.multiple 31 1,.negative,.multiple 64 (-1),.negative,.multiple 32 (-1),
.positive,.positive,.multiple 39 (-1),.multiple 14 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 84 1,.multiple 55 1,.negative,.negative,
.multiple 98 1,.multiple 93 1,.negative,.multiple 57 (-1),.negative,.positive,.multiple 8 (-1),.positive,.multiple 7 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 23 1,.multiple 23 1,.multiple 69 1,.multiple 54 1,.negative,.negative,.negative,.multiple 58 (-1),
.negative,.multiple 27 (-1),.multiple 96 1,.multiple 96 1,.negative,.multiple 16 (-1),.multiple 11 (-1),.positive,.negative,.multiple 59 (-1),.multiple 111 1,.multiple 111 1,
.negative,.multiple 17 (-1),.multiple 123 1,.multiple 123 1,.multiple 88 (-1),.multiple 56 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 35 1,.multiple 13 1,.multiple 36 1,.multiple 24 1,.multiple 84 1,.multiple 55 1,
.negative,.negative,.negative,.negative,.negative,.multiple 57 (-1),.negative,.multiple 26 (-1),.multiple 41 (-1),.multiple 15 (-1),.multiple 8 (-1),.positive,
.multiple 7 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 69 1,.multiple 54 1,
.multiple 95 1,.multiple 92 1,.multiple 119 1,.multiple 112 1,.negative,.multiple 16 (-1),.multiple 28 1,.positive,.negative,.multiple 59 (-1),.negative,.multiple 17 (-1),
.negative,.positive,.negative,.multiple 103 1,.positive,.positive,.multiple 58 1,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 49 (-1),.multiple 102 (-1),.multiple 61 (-1),.multiple 61 (-1),.positive,.multiple 45 (-1),.negative,.positive,
.positive,.positive,.negative,.multiple 63 1,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 68 1,.positive,
.negative,.multiple 87 (-1),.negative,.multiple 81 (-1),.multiple 44 (-1),.multiple 44 (-1),.positive,.multiple 42 (-1),.negative,.multiple 2 (-1),.negative,.positive,
.negative,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.negative,.multiple 66 (-1),.negative,.multiple 124 (-1),.multiple 70 (-1),.multiple 53 (-1),.multiple 112 (-1),.multiple 101 (-1),
.multiple 55 (-1),.multiple 48 (-1),.negative,.negative,.negative,.negative,.multiple 105 1,.multiple 105 1,.multiple 128 1,.multiple 126 1,.multiple 110 1,.multiple 110 1,
.positive,.multiple 135 1,.negative,.positive,.positive,.positive,.negative,.multiple 108 (-1),.negative,.positive,.negative,.multiple 51 (-1),
.negative,.multiple 99 (-1),.multiple 71 (-1),.multiple 43 (-1),.negative,.multiple 87 (-1),.negative,.multiple 5 (-1),.multiple 136 1,.multiple 136 1,.positive,.multiple 139 1,
.negative,.multiple 76 (-1),.negative,.multiple 65 (-1),.negative,.positive,.positive,.positive,.negative,.multiple 50 (-1),.negative,.multiple 46 (-1),
.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.positive,.positive,.multiple 119 1,.multiple 74 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 85 (-1),.multiple 75 1,.negative,.negative,.multiple 0 (-1),.multiple 115 1,.multiple 82 1,.multiple 130 (-1),
.multiple 83 1,.multiple 83 (-1),.multiple 118 1,.multiple 80 (-1),.multiple 133 1,.multiple 73 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 78 1,.multiple 138 (-1),.multiple 79 1,.multiple 132 (-1),.multiple 81 1,.multiple 81 1,
.multiple 117 1,.multiple 129 (-1),.multiple 131 1,.multiple 114 (-1),.multiple 72 1,.multiple 140 (-1),.multiple 77 1,.multiple 77 1,.multiple 113 1,.multiple 137 (-1),.multiple 116 1,.multiple 116 1,
.negative,.positive,.negative,.multiple 74 (-1),.positive,.positive,.multiple 58 1,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 10 1,.multiple 3 1,.multiple 6 1,.multiple 6 1,.positive,.multiple 120 1,.negative,.multiple 67 (-1),
.positive,.positive,.negative,.multiple 108 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.multiple 106 1,.positive,
.negative,.multiple 134 (-1),.negative,.multiple 127 (-1),.multiple 89 1,.multiple 89 1,.positive,.multiple 121 1,.negative,.multiple 125 (-1),.negative,.multiple 104 (-1),
.negative,.multiple 52 (-1),.positive,.positive,.negative,.multiple 50 (-1),.negative,.positive,.negative,.multiple 100 (-1),.positive,.positive,
.negative,.multiple 47 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_7_2.linear,Pascal199Case_7_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 7) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_7_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_7_2
