import PascalFifth_23_2

import PascalOneFifth

namespace PascalWiring_23_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,0],![0,1,0,-1],![0,1,1,-3],![0,2,-1,0],![0,2,1,-1],![0,3,3,-2],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,2,0],![1,0,-3,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,0],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,0],![2,-1,-6,-2],![2,-1,-5,-3],![2,-1,-5,-2],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-2,3],![2,-1,-1,-2],![2,-1,-1,0],![2,-1,0,-1],![2,-1,1,0],![2,-1,2,0],![2,-1,3,2],![2,-1,4,3],![2,0,-5,-1],![2,0,-4,-3],![2,0,-3,-2],![2,0,-3,-1],![2,0,-3,0],![2,0,-1,-3],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,2],![2,0,0,-1],![2,0,1,-1],![2,1,-3,0],![2,1,-2,0],![2,1,-1,-2],![2,1,-1,0],![2,1,0,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,-1,-2],![2,3,1,-1],![2,3,2,-3],![2,3,2,-1],![2,4,-1,-2],![2,4,0,-1],![2,4,3,-3],![2,4,3,-2],![2,4,3,-1],![2,5,-1,-2],![3,0,-1,0],![3,1,-2,0],![3,1,-1,0],![3,2,-1,0],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,-1],![4,1,-3,-2],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,1],![4,1,-1,3],![4,1,1,-1],![4,2,-1,0],![4,2,0,-3],![4,2,1,-1],![4,3,-1,-2],![4,3,-1,1],![4,3,1,-2],![4,3,1,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-3],![4,4,2,-1],![4,5,3,-2],![4,5,3,-1],![4,6,1,-1],![4,7,1,-1],![5,2,-1,0],![5,5,2,-1],![6,3,-2,0],![6,3,0,-2],![6,4,-1,-2],![6,4,-1,1],![6,4,0,-1],![6,4,1,-3],![6,4,1,-2],![6,5,2,-3],![6,6,3,-1],![8,5,-1,-2],![8,5,1,-3],![8,5,1,-2],![8,6,1,-1],![8,6,2,-3],![8,6,2,-1],![8,7,3,-2],![10,7,1,-1],![10,7,2,-3],![10,8,3,-2],![10,8,3,-1],![12,9,3,-2],![12,9,3,-1]]

def wires : List Source := [
.positive,.negative,.multiple 23 (-1),.negative,.positive,.multiple 31 1,.positive,.multiple 79 1,.multiple 123 (-1),.negative,.multiple 117 (-1),.negative,
.multiple 32 (-1),.multiple 32 (-1),.multiple 2 (-1),.multiple 0 (-1),.multiple 96 (-1),.negative,.multiple 1 (-1),.multiple 1 (-1),.multiple 73 1,.positive,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 77 1,.multiple 114 (-1),.negative,.multiple 95 (-1),.negative,
.multiple 28 1,.multiple 28 1,.multiple 74 1,.positive,.multiple 70 (-1),.negative,.multiple 26 (-1),.negative,.positive,.positive,.multiple 21 (-1),.negative,
.positive,.negative,.positive,.multiple 25 1,.multiple 69 (-1),.negative,.positive,.positive,.multiple 20 (-1),.negative,.positive,.positive,
.positive,.negative,.positive,.multiple 31 1,.positive,.multiple 30 1,.positive,.multiple 79 1,.multiple 117 (-1),.negative,.multiple 97 (-1),.negative,
.multiple 24 1,.positive,.multiple 73 1,.positive,.multiple 94 (-1),.negative,.multiple 71 (-1),.negative,.multiple 22 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 29 1,.positive,.multiple 77 1,.multiple 114 (-1),.negative,.multiple 95 (-1),.negative,.multiple 74 1,.positive,
.positive,.positive,.positive,.positive,.multiple 21 (-1),.negative,.positive,.negative,.positive,.multiple 25 1,.positive,.multiple 75 1,
.multiple 69 (-1),.negative,.positive,.negative,.multiple 14 (-1),.negative,.positive,.multiple 27 1,.positive,.multiple 72 1,.multiple 122 (-1),.negative,
.multiple 107 (-1),.negative,.multiple 33 (-1),.multiple 33 (-1),.multiple 8 (-1),.multiple 3 (-1),.multiple 92 (-1),.negative,.multiple 5 (-1),.multiple 5 (-1),.multiple 49 1,.positive,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 65 1,.multiple 101 (-1),.negative,
.multiple 91 (-1),.negative,.multiple 18 1,.multiple 18 1,.multiple 50 1,.positive,.multiple 43 (-1),.negative,.multiple 17 (-1),.negative,.positive,.positive,
.multiple 12 (-1),.negative,.positive,.negative,.positive,.multiple 16 1,.multiple 39 (-1),.negative,.positive,.positive,.multiple 11 (-1),.negative,
.positive,.positive,.positive,.negative,.positive,.multiple 27 1,.positive,.multiple 23 1,.positive,.multiple 72 1,.multiple 107 (-1),.negative,
.multiple 93 (-1),.negative,.multiple 15 1,.positive,.multiple 49 1,.positive,.multiple 90 (-1),.negative,.multiple 47 (-1),.negative,.multiple 13 (-1),.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 19 1,.positive,.multiple 65 1,.multiple 101 (-1),.negative,.multiple 91 (-1),.negative,
.multiple 50 1,.positive,.positive,.positive,.positive,.positive,.multiple 12 (-1),.negative,.positive,.negative,.positive,.multiple 16 1,
.positive,.multiple 57 1,.multiple 39 (-1),.negative,.positive,.multiple 78 1,.multiple 43 (-1),.multiple 116 1,.positive,.multiple 117 1,.positive,.multiple 132 1,
.multiple 145 (-1),.negative,.multiple 143 (-1),.negative,.multiple 119 (-1),.multiple 119 (-1),.multiple 88 (-1),.multiple 118 (-1),.multiple 138 (-1),.negative,.multiple 83 (-1),.multiple 83 (-1),
.multiple 44 1,.multiple 82 (-1),.multiple 104 1,.multiple 7 (-1),.multiple 68 (-1),.multiple 68 1,.multiple 60 (-1),.multiple 112 1,.multiple 42 (-1),.multiple 131 1,.positive,.multiple 139 1,
.multiple 144 (-1),.negative,.multiple 142 (-1),.negative,.multiple 87 (-1),.multiple 87 (-1),.multiple 10 (-1),.multiple 86 (-1),.multiple 135 (-1),.multiple 58 1,.multiple 130 (-1),.multiple 59 1,
.multiple 61 1,.multiple 61 1,.multiple 125 (-1),.multiple 108 1,.multiple 103 (-1),.multiple 129 1,.multiple 41 (-1),.multiple 137 1,.multiple 141 (-1),.multiple 40 1,.multiple 45 1,.multiple 45 1,
.multiple 134 (-1),.multiple 102 1,.multiple 105 1,.multiple 105 1,.multiple 67 (-1),.negative,.multiple 124 (-1),.negative,.multiple 65 (-1),.negative,.multiple 64 (-1),.multiple 73 (-1),
.multiple 106 (-1),.negative,.multiple 63 (-1),.negative,.multiple 111 1,.multiple 111 1,.multiple 127 1,.positive,.multiple 62 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.positive,.negative,.multiple 56 (-1),.negative,.multiple 99 (-1),.negative,.multiple 53 (-1),.negative,
.multiple 46 (-1),.negative,.positive,.negative,.positive,.positive,.positive,.positive,.multiple 38 (-1),.negative,.positive,.negative,
.positive,.positive,.multiple 37 (-1),.negative,.multiple 36 (-1),.negative,.multiple 34 (-1),.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.multiple 76 1,.positive,.multiple 115 1,
.multiple 121 (-1),.negative,.multiple 120 (-1),.negative,.multiple 113 (-1),.multiple 113 (-1),.multiple 109 (-1),.multiple 66 (-1),.multiple 85 (-1),.negative,.multiple 68 (-1),.multiple 68 (-1),
.multiple 48 (-1),.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 80 1,
.multiple 89 (-1),.negative,.multiple 84 (-1),.negative,.multiple 59 (-1),.multiple 59 (-1),.multiple 46 (-1),.positive,.multiple 51 1,.negative,.positive,.negative,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.multiple 52 1,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.negative,.multiple 43 (-1),.negative,.positive,.multiple 76 1,.positive,.multiple 115 1,
.multiple 140 (-1),.negative,.multiple 136 (-1),.negative,.multiple 81 (-1),.multiple 81 (-1),.multiple 9 (-1),.multiple 4 (-1),.multiple 128 (-1),.negative,.multiple 6 (-1),.multiple 6 (-1),
.positive,.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 110 1,
.multiple 133 (-1),.negative,.multiple 126 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 100 (-1),.negative,.multiple 55 (-1),.negative,
.positive,.positive,.multiple 37 (-1),.negative,.positive,.negative,.positive,.multiple 54 1,.multiple 98 (-1),.negative,.positive,.positive,
.multiple 35 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_23_2.linear,PascalFifth_23_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 23) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_23_2.nonnegative x hx

#print axioms control

end PascalWiring_23_2
