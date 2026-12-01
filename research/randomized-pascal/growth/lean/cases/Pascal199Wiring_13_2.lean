import Pascal199Case_13_2

import Pascal199Observable

namespace Pascal199Wiring_13_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,2,-1],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,-1,2],![0,2,0,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-2],![1,1,1,-2],![1,1,1,-1],![1,2,-1,-1],![1,2,2,-1],![2,-4,-2,1],![2,-3,-2,-4],![2,-3,-2,1],![2,-3,-1,1],![2,-2,-2,-3],![2,-2,0,-3],![2,-2,0,1],![2,-2,1,-2],![2,-1,-3,-3],![2,-1,-2,-2],![2,-1,-2,1],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,0],![2,-1,0,1],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,2,2],![2,0,-3,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-1],![2,0,0,-3],![2,0,0,-1],![2,0,2,-1],![2,1,-2,-5],![2,1,-2,-4],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,1],![2,1,-1,-3],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,2,-1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,-1,-1],![3,1,1,-2],![3,2,-1,-1],![3,2,2,-1],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-3],![4,-1,0,2],![4,-1,2,-1],![4,0,-1,-2],![4,0,2,-1],![4,1,-2,-2],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,3,2,-1],![4,4,2,-1],![5,2,-1,-1],![5,2,2,-1],![6,1,0,-2],![6,1,1,-2],![6,2,0,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![8,3,1,-1],![8,3,2,-1],![8,4,1,-2],![8,4,2,-1],![10,4,2,-1],![10,5,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 17 1,.multiple 55 1,.multiple 56 1,.negative,.multiple 121 (-1),
.negative,.multiple 92 (-1),.multiple 16 (-1),.multiple 16 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 37 (-1),
.positive,.positive,.negative,.multiple 87 (-1),.negative,.positive,.negative,.multiple 8 (-1),.negative,.multiple 12 (-1),.multiple 54 1,.multiple 57 1,
.negative,.multiple 109 (-1),.negative,.multiple 91 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 95 (-1),.negative,.multiple 84 (-1),
.negative,.multiple 36 (-1),.positive,.positive,.negative,.multiple 39 (-1),.negative,.multiple 7 (-1),.negative,.multiple 69 (-1),.positive,.positive,
.negative,.multiple 35 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 17 1,
.multiple 55 1,.multiple 56 1,.negative,.multiple 110 (-1),.negative,.multiple 92 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 97 (-1),.negative,.multiple 37 (-1),.negative,.multiple 87 (-1),.negative,.multiple 40 (-1),.negative,.multiple 42 (-1),.negative,.multiple 8 (-1),
.negative,.multiple 12 (-1),.multiple 25 1,.multiple 28 1,.multiple 14 1,.multiple 18 1,.multiple 54 1,.multiple 57 1,.negative,.multiple 91 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 39 (-1),.multiple 24 1,.multiple 29 1,.negative,.multiple 69 (-1),.negative,.multiple 35 (-1),
.positive,.positive,.multiple 38 (-1),.multiple 15 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 75 1,.multiple 52 1,.negative,.negative,
.multiple 96 1,.multiple 90 1,.negative,.multiple 59 (-1),.negative,.positive,.multiple 3 (-1),.positive,.multiple 1 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 22 1,.multiple 22 1,.multiple 65 1,.multiple 51 1,.negative,.negative,.negative,.multiple 63 (-1),
.negative,.multiple 31 (-1),.multiple 94 1,.multiple 94 1,.negative,.multiple 20 (-1),.multiple 9 (-1),.positive,.negative,.multiple 64 (-1),.multiple 105 1,.multiple 105 1,
.negative,.multiple 21 (-1),.multiple 120 1,.multiple 120 1,.multiple 86 (-1),.multiple 55 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 13 1,.multiple 34 1,.multiple 23 1,.multiple 75 1,.multiple 52 1,
.negative,.negative,.negative,.negative,.negative,.multiple 59 (-1),.negative,.multiple 30 (-1),.multiple 41 (-1),.multiple 19 (-1),.multiple 3 (-1),.positive,
.multiple 1 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 65 1,.multiple 51 1,
.multiple 93 1,.multiple 89 1,.multiple 114 1,.multiple 106 1,.negative,.multiple 20 (-1),.multiple 32 1,.positive,.negative,.multiple 64 (-1),.negative,.multiple 21 (-1),
.negative,.positive,.negative,.multiple 99 1,.positive,.positive,.multiple 63 1,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 49 (-1),.multiple 101 (-1),.multiple 60 (-1),.multiple 60 (-1),.positive,.multiple 45 (-1),.negative,.negative,
.positive,.positive,.negative,.multiple 53 1,.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 46 (-1),.multiple 46 (-1),.positive,.multiple 43 (-1),.negative,.negative,.negative,.multiple 67 1,
.negative,.multiple 80 1,.positive,.positive,.negative,.multiple 107 1,.negative,.positive,.negative,.multiple 78 1,.positive,.positive,
.negative,.multiple 115 1,.positive,.positive,.negative,.multiple 70 (-1),.negative,.multiple 123 (-1),.multiple 68 (-1),.multiple 54 (-1),.multiple 106 (-1),.multiple 98 (-1),
.multiple 52 (-1),.multiple 47 (-1),.negative,.negative,.negative,.negative,.multiple 103 1,.multiple 103 1,.multiple 124 1,.multiple 122 1,.multiple 108 1,.multiple 108 1,
.positive,.multiple 131 1,.negative,.negative,.positive,.positive,.negative,.multiple 111 (-1),.negative,.positive,.negative,.multiple 58 (-1),
.negative,.multiple 100 (-1),.multiple 66 (-1),.multiple 44 (-1),.negative,.negative,.negative,.negative,.multiple 130 1,.multiple 130 1,.positive,.multiple 134 1,
.negative,.negative,.negative,.multiple 71 (-1),.negative,.multiple 4 1,.positive,.positive,.negative,.multiple 61 (-1),.negative,.multiple 48 (-1),
.negative,.multiple 2 1,.positive,.positive,.negative,.multiple 10 1,.positive,.positive,.positive,.positive,.multiple 114 1,.multiple 84 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 76 (-1),.multiple 85 1,.negative,.negative,.positive,.positive,.multiple 74 1,.multiple 129 (-1),
.multiple 83 1,.multiple 83 (-1),.multiple 117 1,.multiple 82 (-1),.multiple 126 1,.multiple 81 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 80 (-1),.multiple 80 (-1),.multiple 77 (-1),.multiple 0 1,.negative,.negative,.multiple 73 1,.multiple 133 (-1),.multiple 79 1,.multiple 128 (-1),.positive,.positive,
.multiple 113 1,.multiple 127 (-1),.multiple 125 1,.multiple 116 (-1),.multiple 72 1,.multiple 135 (-1),.positive,.positive,.multiple 112 1,.multiple 132 (-1),.positive,.positive,
.negative,.positive,.negative,.multiple 84 (-1),.positive,.positive,.multiple 63 1,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 11 1,.multiple 5 1,.multiple 6 1,.multiple 6 1,.positive,.multiple 118 1,.negative,.negative,
.positive,.positive,.negative,.multiple 111 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 88 1,.multiple 88 1,.positive,.multiple 119 1,.negative,.negative,.negative,.multiple 104 (-1),
.negative,.multiple 62 (-1),.positive,.positive,.negative,.multiple 61 (-1),.negative,.positive,.negative,.multiple 102 (-1),.positive,.positive,
.negative,.multiple 50 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_13_2.linear,Pascal199Case_13_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 13) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_13_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_13_2
