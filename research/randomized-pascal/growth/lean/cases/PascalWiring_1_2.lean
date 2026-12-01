import PascalFifth_1_2

import PascalOneFifth

namespace PascalWiring_1_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-1,-1],![0,1,-1,1],![0,1,1,-2],![0,2,-1,-1],![0,2,1,-1],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,2,2],![1,0,-3,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-1],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,2,-1],![1,2,-1,-1],![2,-1,-6,-4],![2,-1,-5,-3],![2,-1,-5,-2],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-3,-1],![2,-1,-2,-5],![2,-1,-2,-4],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,-1,1],![2,-1,0,1],![2,-1,1,1],![2,-1,2,2],![2,-1,3,1],![2,-1,4,1],![2,0,-5,-4],![2,0,-4,-1],![2,0,-3,-3],![2,0,-3,-2],![2,0,-3,-1],![2,0,-1,-4],![2,0,-1,-3],![2,0,-1,-2],![2,0,-1,1],![2,0,1,-1],![2,1,-3,-3],![2,1,-2,-2],![2,1,-1,-1],![2,1,-1,1],![2,1,0,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,3,-1,1],![2,3,1,-1],![2,3,2,-1],![2,4,-1,1],![2,5,-1,1],![3,0,-1,-1],![3,1,-2,-2],![3,1,-1,-1],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,-1],![4,1,-3,-1],![4,1,-2,-2],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,0,-1],![4,1,1,-1],![4,2,-1,-1],![4,2,0,-3],![4,3,-1,-2],![4,3,-1,1],![4,3,0,-1],![4,3,1,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,3,-2,-2],![6,3,0,-2],![6,4,-1,-2],![6,4,-1,1],![6,4,1,-2],![6,4,1,-1],![6,5,1,-1],![6,5,2,-1],![8,5,-1,1],![8,5,0,-1],![8,5,1,-2],![8,5,1,-1],![8,6,1,-1],![8,6,2,-1],![10,7,1,-1],![10,7,2,-1]]

def wires : List Source := [
.negative,.positive,.negative,.multiple 12 (-1),.multiple 24 1,.positive,.multiple 67 1,.positive,.negative,.multiple 107 (-1),.negative,.multiple 98 (-1),
.multiple 30 (-1),.multiple 30 (-1),.multiple 3 (-1),.multiple 7 (-1),.negative,.multiple 81 (-1),.multiple 4 (-1),.multiple 4 (-1),.positive,.multiple 46 1,.positive,.positive,
.negative,.positive,.negative,.positive,.negative,.positive,.multiple 61 1,.positive,.negative,.multiple 91 (-1),.negative,.multiple 80 (-1),
.multiple 16 1,.multiple 16 1,.positive,.multiple 47 1,.negative,.multiple 40 (-1),.negative,.multiple 15 (-1),.positive,.positive,.negative,.multiple 10 (-1),
.negative,.positive,.multiple 14 1,.positive,.negative,.multiple 35 (-1),.positive,.positive,.negative,.multiple 9 (-1),.positive,.positive,
.negative,.positive,.multiple 24 1,.positive,.multiple 19 1,.positive,.multiple 67 1,.positive,.negative,.multiple 98 (-1),.negative,.multiple 82 (-1),
.positive,.multiple 13 1,.positive,.multiple 46 1,.negative,.multiple 79 (-1),.negative,.multiple 43 (-1),.negative,.multiple 11 (-1),.negative,.positive,
.negative,.positive,.multiple 17 1,.positive,.multiple 61 1,.positive,.negative,.multiple 91 (-1),.negative,.multiple 80 (-1),.positive,.multiple 47 1,
.positive,.positive,.positive,.positive,.negative,.multiple 10 (-1),.negative,.positive,.multiple 14 1,.positive,.multiple 52 1,.positive,
.negative,.multiple 35 (-1),.positive,.positive,.multiple 28 (-1),.multiple 19 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 73 1,.multiple 66 1,
.multiple 87 1,.multiple 84 1,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 23 1,.multiple 23 1,.multiple 71 1,.multiple 65 1,.negative,.multiple 69 (-1),.negative,.multiple 25 (-1),.multiple 86 1,.multiple 86 1,
.negative,.multiple 21 (-1),.multiple 2 (-1),.positive,.multiple 26 1,.positive,.negative,.multiple 70 (-1),.multiple 104 1,.multiple 104 1,.negative,.multiple 22 (-1),
.multiple 108 1,.multiple 108 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 27 1,.multiple 18 1,.multiple 73 1,.multiple 66 1,.negative,.negative,.negative,.multiple 68 (-1),.multiple 29 (-1),.multiple 20 (-1),
.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 71 1,.multiple 65 1,.multiple 85 1,.multiple 83 1,.multiple 106 1,.multiple 105 1,.negative,.multiple 21 (-1),.multiple 2 (-1),.positive,.multiple 26 1,.positive,
.positive,.positive,.negative,.multiple 70 (-1),.negative,.positive,.negative,.positive,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 63 (-1),.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 45 (-1),.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 74 1,.positive,
.negative,.multiple 78 (-1),.negative,.multiple 77 (-1),.multiple 58 (-1),.multiple 58 (-1),.positive,.multiple 44 (-1),.negative,.multiple 48 1,.negative,.positive,
.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.multiple 49 1,.positive,.positive,
.negative,.positive,.positive,.positive,.negative,.multiple 62 (-1),.negative,.multiple 109 (-1),.multiple 72 (-1),.multiple 61 (-1),.multiple 66 (-1),.multiple 60 (-1),
.negative,.negative,.negative,.negative,.multiple 100 1,.multiple 100 1,.multiple 115 1,.multiple 111 1,.negative,.negative,.multiple 102 1,.multiple 102 1,
.positive,.multiple 118 1,.positive,.positive,.negative,.positive,.negative,.multiple 53 (-1),.negative,.multiple 88 (-1),.multiple 75 (-1),.multiple 50 (-1),
.negative,.multiple 44 (-1),.negative,.multiple 8 1,.multiple 121 1,.multiple 121 1,.positive,.multiple 123 1,.negative,.multiple 36 (-1),.negative,.positive,
.positive,.positive,.negative,.multiple 34 (-1),.negative,.multiple 32 (-1),.negative,.multiple 31 (-1),.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.positive,.positive,.multiple 106 1,.multiple 40 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 76 (-1),.multiple 41 1,.multiple 6 (-1),.multiple 94 1,.multiple 64 1,.multiple 64 (-1),.multiple 103 1,.multiple 57 (-1),.multiple 116 1,.multiple 39 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 55 1,.multiple 120 (-1),.multiple 56 1,.multiple 114 (-1),
.multiple 58 1,.multiple 58 1,.multiple 99 1,.multiple 110 (-1),.multiple 113 1,.multiple 93 (-1),.multiple 122 1,.multiple 38 (-1),.multiple 37 1,.multiple 124 (-1),.multiple 42 1,.multiple 42 1,
.multiple 92 1,.multiple 119 (-1),.multiple 95 1,.multiple 95 1,.negative,.positive,.negative,.multiple 40 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 5 (-1),.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 96 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 101 1,.positive,
.negative,.multiple 117 (-1),.negative,.multiple 112 (-1),.multiple 59 1,.multiple 59 1,.positive,.multiple 97 1,.negative,.multiple 90 (-1),.negative,.multiple 54 (-1),
.positive,.positive,.negative,.multiple 34 (-1),.negative,.positive,.multiple 51 1,.positive,.negative,.multiple 89 (-1),.positive,.positive,
.negative,.multiple 33 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_1_2.linear,PascalFifth_1_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 1) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_1_2.nonnegative x hx

#print axioms control

end PascalWiring_1_2
