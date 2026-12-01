import Pascal199Case_11_2

import Pascal199Observable

namespace Pascal199Wiring_11_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,1],![0,1,0,-2],![0,1,1,-2],![0,1,1,-1],![0,2,-1,0],![0,2,-1,2],![0,2,0,-1],![0,2,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,1],![2,-1,-3,1],![2,-1,-2,-3],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,0],![2,-1,1,1],![2,-1,2,-2],![2,-1,2,1],![2,0,-3,-4],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,1,-4],![2,0,1,-2],![2,0,2,-1],![2,1,-2,-3],![2,1,-2,1],![2,1,-1,1],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-1],![4,1,1,-2],![4,1,2,-3],![4,1,2,-1],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,2,-3],![4,2,2,-1],![4,3,1,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,2,-1],![5,5,2,-1],![6,3,1,-2],![6,3,2,-1],![6,3,3,-2],![6,4,1,-2],![6,4,2,-1],![6,4,3,-2],![6,5,2,-1],![6,5,3,-1],![8,5,2,-2],![8,5,3,-1],![8,5,4,-1],![8,6,4,-1],![10,7,4,-1],![10,7,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 38 (-1),.multiple 27 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 84 1,.multiple 78 1,.negative,.negative,
.multiple 97 1,.multiple 94 1,.negative,.multiple 80 (-1),.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 31 1,.multiple 31 1,.multiple 83 1,.multiple 77 1,.negative,.negative,.negative,.multiple 81 (-1),
.negative,.multiple 34 (-1),.multiple 96 1,.multiple 96 1,.negative,.multiple 29 (-1),.multiple 2 (-1),.positive,.negative,.multiple 82 (-1),.multiple 117 1,.multiple 117 1,
.negative,.multiple 30 (-1),.multiple 121 1,.multiple 121 1,.multiple 86 (-1),.multiple 79 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 36 1,.multiple 26 1,.multiple 37 1,.multiple 32 1,.multiple 84 1,.multiple 78 1,
.negative,.negative,.negative,.negative,.negative,.multiple 80 (-1),.negative,.multiple 33 (-1),.multiple 40 (-1),.multiple 28 (-1),.multiple 1 (-1),.positive,
.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 83 1,.multiple 77 1,
.multiple 95 1,.multiple 93 1,.multiple 119 1,.multiple 118 1,.negative,.multiple 29 (-1),.multiple 35 1,.positive,.negative,.multiple 82 (-1),.negative,.multiple 30 (-1),
.positive,.negative,.multiple 16 (-1),.negative,.positive,.multiple 39 1,.positive,.multiple 38 1,.positive,.multiple 86 1,.multiple 120 (-1),.negative,
.multiple 92 (-1),.negative,.multiple 41 (-1),.multiple 41 (-1),.multiple 12 (-1),.multiple 7 (-1),.multiple 8 (-1),.multiple 8 (-1),.multiple 51 1,.positive,.multiple 25 (-1),.negative,
.positive,.positive,.multiple 49 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 75 1,
.multiple 104 (-1),.negative,.multiple 91 (-1),.negative,.multiple 22 1,.multiple 22 1,.multiple 52 1,.positive,.multiple 89 (-1),.negative,.multiple 48 (-1),.negative,
.multiple 19 (-1),.negative,.positive,.positive,.multiple 14 (-1),.negative,.positive,.negative,.multiple 47 (-1),.negative,.positive,.positive,
.multiple 13 (-1),.negative,.positive,.positive,.multiple 50 (-1),.negative,.positive,.negative,.positive,.multiple 39 1,.positive,.multiple 38 1,
.positive,.multiple 86 1,.multiple 113 (-1),.negative,.multiple 92 (-1),.negative,.multiple 17 1,.positive,.multiple 21 1,.positive,.multiple 51 1,.positive,
.multiple 90 (-1),.negative,.multiple 25 (-1),.negative,.multiple 49 (-1),.negative,.multiple 20 (-1),.negative,.multiple 15 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 24 1,.positive,.multiple 23 1,.positive,.multiple 75 1,.multiple 91 (-1),.negative,.multiple 52 1,.positive,
.positive,.positive,.positive,.positive,.multiple 14 (-1),.negative,.positive,.multiple 18 1,.multiple 47 (-1),.negative,.multiple 13 (-1),.negative,
.positive,.positive,.multiple 48 (-1),.multiple 118 1,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 53 1,.multiple 87 (-1),.negative,.negative,
.positive,.multiple 3 (-1),.multiple 123 (-1),.multiple 70 1,.multiple 73 (-1),.multiple 73 1,.multiple 66 (-1),.multiple 114 1,.multiple 45 (-1),.multiple 128 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 131 (-1),.multiple 62 1,
.multiple 126 (-1),.multiple 63 1,.positive,.positive,.multiple 122 (-1),.multiple 109 1,.multiple 100 (-1),.multiple 125 1,.multiple 134 (-1),.multiple 42 1,.multiple 61 1,.multiple 61 1,
.multiple 130 (-1),.multiple 98 1,.positive,.positive,.multiple 76 (-1),.negative,.multiple 124 (-1),.negative,.multiple 75 (-1),.multiple 85 (-1),.multiple 112 (-1),.multiple 119 (-1),
.multiple 74 (-1),.multiple 84 (-1),.negative,.negative,.multiple 6 1,.negative,.multiple 115 1,.multiple 115 1,.multiple 127 1,.multiple 129 1,.multiple 116 1,.multiple 116 1,
.multiple 132 1,.positive,.positive,.negative,.positive,.positive,.multiple 106 (-1),.negative,.positive,.negative,.multiple 68 (-1),.negative,
.multiple 105 (-1),.negative,.multiple 67 (-1),.multiple 88 (-1),.multiple 59 (-1),.negative,.multiple 11 1,.negative,.multiple 133 1,.multiple 133 1,.multiple 135 1,.positive,
.multiple 58 (-1),.negative,.multiple 57 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 56 (-1),.negative,.multiple 55 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.positive,.positive,.positive,.multiple 81 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 54 (-1),.positive,.negative,.negative,.positive,.positive,.multiple 46 1,.negative,
.positive,.negative,.positive,.multiple 72 (-1),.positive,.multiple 71 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.multiple 59 (-1),.multiple 9 1,.negative,.negative,.multiple 44 1,.negative,.multiple 65 1,.negative,.positive,.positive,
.multiple 102 1,.negative,.positive,.multiple 111 (-1),.multiple 43 1,.negative,.positive,.positive,.multiple 99 1,.negative,.positive,.positive,
.positive,.positive,.multiple 48 (-1),.multiple 81 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 103 1,.positive,.negative,.negative,
.positive,.positive,.multiple 106 (-1),.negative,.positive,.negative,.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 64 1,.multiple 64 1,.multiple 101 1,.multiple 110 1,.negative,.negative,.multiple 107 (-1),.negative,
.multiple 69 (-1),.negative,.positive,.positive,.multiple 56 (-1),.negative,.positive,.multiple 10 (-1),.multiple 108 (-1),.negative,.positive,.positive,
.multiple 60 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_11_2.linear,Pascal199Case_11_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 11) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_11_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_11_2
