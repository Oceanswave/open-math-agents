import PascalFifth_5_2

import PascalOneFifth

namespace PascalWiring_5_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,1,4],![2,-1,1,6],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,1],![2,0,0,-3],![2,0,1,-1],![2,1,-2,-3],![2,1,-1,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-4],![2,3,1,-2],![2,4,1,-4],![2,4,1,-3],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,5,2,-2],![2,5,3,-1],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,2],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,2,-1],![4,5,2,-3],![4,6,3,-1],![4,7,4,-1],![5,2,2,-1],![5,5,2,-1],![6,3,1,-2],![6,3,2,-1],![6,4,1,-2],![6,4,2,-1],![6,4,3,-1],![6,5,3,-2],![6,6,3,-2],![8,5,2,-2],![8,5,3,-1],![8,6,3,-1],![8,6,4,-1],![8,7,4,-1],![10,7,4,-1],![10,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 40 (-1),.multiple 23 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 75 1,.multiple 50 1,.multiple 101 1,.multiple 98 1,
.negative,.positive,.multiple 8 (-1),.positive,.multiple 7 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 27 1,.multiple 27 1,.multiple 70 1,.multiple 49 1,.negative,.multiple 52 (-1),.negative,.multiple 28 (-1),.multiple 100 1,.multiple 100 1,.negative,.multiple 25 (-1),
.multiple 15 (-1),.positive,.multiple 29 1,.positive,.negative,.multiple 53 (-1),.multiple 111 1,.multiple 111 1,.negative,.multiple 26 (-1),.multiple 126 1,.multiple 126 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 30 1,.multiple 22 1,.multiple 75 1,.multiple 50 1,.negative,.negative,.negative,.multiple 51 (-1),.multiple 43 (-1),.multiple 24 (-1),.multiple 8 (-1),.positive,
.multiple 7 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 70 1,.multiple 49 1,
.multiple 99 1,.multiple 97 1,.multiple 117 1,.multiple 112 1,.negative,.multiple 25 (-1),.multiple 15 (-1),.positive,.multiple 29 1,.positive,.positive,.positive,
.negative,.multiple 53 (-1),.positive,.negative,.multiple 34 (-1),.negative,.positive,.multiple 41 1,.positive,.multiple 86 1,.multiple 127 (-1),.negative,
.multiple 122 (-1),.negative,.multiple 42 (-1),.multiple 42 (-1),.multiple 2 (-1),.multiple 0 (-1),.multiple 104 (-1),.negative,.multiple 1 (-1),.multiple 1 (-1),.multiple 80 1,.positive,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 84 1,.multiple 121 (-1),.negative,
.multiple 103 (-1),.negative,.multiple 38 1,.multiple 38 1,.multiple 81 1,.positive,.multiple 78 (-1),.negative,.multiple 37 (-1),.negative,.positive,.positive,
.multiple 32 (-1),.negative,.positive,.negative,.positive,.multiple 36 1,.multiple 77 (-1),.negative,.positive,.positive,.multiple 31 (-1),.negative,
.positive,.positive,.positive,.negative,.positive,.multiple 41 1,.positive,.multiple 40 1,.positive,.multiple 86 1,.multiple 122 (-1),.negative,
.multiple 105 (-1),.negative,.multiple 35 1,.positive,.multiple 80 1,.positive,.multiple 102 (-1),.negative,.multiple 79 (-1),.negative,.multiple 33 (-1),.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 39 1,.positive,.multiple 84 1,.multiple 121 (-1),.negative,.multiple 103 (-1),.negative,
.multiple 81 1,.positive,.positive,.positive,.positive,.positive,.multiple 32 (-1),.negative,.positive,.negative,.positive,.multiple 36 1,
.positive,.multiple 82 1,.multiple 77 (-1),.negative,.positive,.positive,.multiple 78 (-1),.multiple 112 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 87 1,.multiple 54 (-1),.positive,.positive,.multiple 74 (-1),.multiple 74 1,.multiple 73 (-1),.multiple 116 1,.multiple 72 (-1),.multiple 129 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 10 1,.multiple 56 (-1),.multiple 137 (-1),.multiple 46 1,.multiple 131 (-1),.multiple 66 1,
.positive,.positive,.multiple 130 (-1),.multiple 108 1,.multiple 113 (-1),.multiple 128 1,.multiple 64 (-1),.multiple 136 1,.multiple 140 (-1),.multiple 44 1,.positive,.positive,
.multiple 135 (-1),.multiple 106 1,.positive,.positive,.multiple 85 (-1),.negative,.multiple 134 (-1),.negative,.multiple 84 (-1),.multiple 76 (-1),.multiple 83 (-1),.multiple 75 (-1),
.negative,.negative,.negative,.negative,.multiple 119 1,.multiple 119 1,.multiple 133 1,.multiple 132 1,.negative,.negative,.multiple 120 1,.multiple 120 1,
.multiple 139 1,.positive,.positive,.positive,.multiple 6 (-1),.multiple 6 1,.multiple 89 (-1),.negative,.multiple 123 (-1),.negative,.multiple 88 (-1),.multiple 71 (-1),
.negative,.multiple 61 (-1),.negative,.multiple 11 1,.multiple 138 1,.multiple 138 1,.multiple 141 1,.positive,.multiple 93 (-1),.multiple 60 (-1),.multiple 13 (-1),.multiple 12 1,
.positive,.positive,.multiple 92 (-1),.multiple 59 (-1),.multiple 91 (-1),.multiple 58 (-1),.multiple 90 (-1),.multiple 57 (-1),.multiple 19 (-1),.multiple 16 1,.positive,.positive,
.multiple 18 (-1),.multiple 17 1,.positive,.positive,.positive,.positive,.positive,.multiple 52 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.multiple 55 1,.multiple 4 (-1),.positive,.positive,.negative,.positive,.multiple 69 (-1),.positive,.multiple 48 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 65 1,.negative,.multiple 68 1,.negative,
.positive,.positive,.multiple 115 1,.negative,.positive,.multiple 110 (-1),.positive,.multiple 47 (-1),.multiple 45 1,.negative,.multiple 62 1,.multiple 62 1,
.multiple 107 1,.negative,.positive,.positive,.positive,.positive,.multiple 78 (-1),.multiple 52 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 118 1,.positive,.positive,.positive,.multiple 6 (-1),.multiple 6 1,.multiple 5 (-1),.multiple 14 1,.multiple 3 (-1),.multiple 21 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 67 1,.multiple 67 1,.multiple 114 1,.multiple 109 1,.multiple 124 (-1),.negative,.multiple 94 (-1),.negative,
.positive,.positive,.multiple 92 (-1),.multiple 59 (-1),.multiple 9 (-1),.multiple 20 1,.positive,.multiple 96 1,.multiple 125 (-1),.negative,.positive,.positive,
.multiple 95 (-1),.multiple 63 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_5_2.linear,PascalFifth_5_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 5) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_5_2.nonnegative x hx

#print axioms control

end PascalWiring_5_2
