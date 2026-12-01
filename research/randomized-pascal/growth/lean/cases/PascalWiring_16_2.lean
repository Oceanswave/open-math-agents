import PascalFifth_16_2

import PascalOneFifth

namespace PascalWiring_16_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,1,-2,-2],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,1,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,0,-3],![1,1,-2,-2],![1,1,1,-2],![1,2,-1,-1],![1,2,2,-1],![2,-4,-1,1],![2,-3,-6,-4],![2,-3,-5,-4],![2,-3,-1,1],![2,-3,0,1],![2,-2,-5,-3],![2,-2,-5,-2],![2,-2,-4,-1],![2,-2,-3,-3],![2,-2,-1,1],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-3,-2],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,0,1],![2,-1,1,1],![2,-1,2,2],![2,0,-3,-3],![2,0,-3,-1],![2,0,-1,-1],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-5],![2,1,-2,-4],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,1],![2,1,-1,-4],![2,1,-1,-3],![2,1,-1,-2],![2,1,-1,1],![2,1,0,-1],![2,1,1,-2],![2,1,2,-1],![2,2,-1,-1],![2,2,-1,1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-1,-1],![3,1,1,-2],![3,1,1,-1],![3,2,-1,-1],![3,2,2,-1],![4,-1,-4,-3],![4,-1,-4,-1],![4,-1,1,2],![4,-1,2,2],![4,0,-3,-1],![4,0,-1,-2],![4,0,-1,1],![4,1,-2,-2],![4,1,-1,-1],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,0,-1],![4,4,1,-1],![5,2,-1,-1],![5,2,2,-1],![6,1,-2,-2],![6,1,-1,-2],![6,1,-1,1],![6,2,1,-1],![6,3,0,-2],![6,3,1,-2],![6,3,1,-1],![6,3,2,-1],![8,2,-1,1],![8,3,0,-1],![8,3,1,-1],![8,4,1,-2],![8,4,1,-1],![8,4,2,-1],![10,4,1,-1],![10,5,2,-1]]

def wires : List Source := [
.positive,.positive,.multiple 13 (-1),.multiple 31 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 50 1,.multiple 77 1,.multiple 85 1,.multiple 90 1,
.positive,.negative,.positive,.multiple 7 (-1),.positive,.multiple 6 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 21 1,.multiple 21 1,.multiple 49 1,.multiple 63 1,.multiple 53 (-1),.negative,.multiple 23 (-1),.negative,.multiple 88 1,.multiple 88 1,.multiple 15 (-1),.negative,
.positive,.multiple 10 (-1),.positive,.multiple 24 1,.multiple 54 (-1),.negative,.multiple 101 1,.multiple 101 1,.multiple 16 (-1),.negative,.multiple 113 1,.multiple 113 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 12 1,.multiple 29 1,.multiple 50 1,.multiple 77 1,.negative,.negative,.multiple 52 (-1),.negative,.multiple 14 (-1),.multiple 33 (-1),.positive,.multiple 7 (-1),
.positive,.multiple 6 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 49 1,.multiple 63 1,
.multiple 84 1,.multiple 87 1,.multiple 102 1,.multiple 109 1,.multiple 15 (-1),.negative,.positive,.multiple 10 (-1),.positive,.multiple 24 1,.positive,.positive,
.multiple 54 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 22 1,.multiple 55 1,.multiple 51 1,.multiple 112 (-1),.negative,
.multiple 99 (-1),.negative,.multiple 17 (-1),.multiple 17 (-1),.positive,.positive,.multiple 86 (-1),.negative,.positive,.positive,.positive,.positive,
.positive,.positive,.positive,.negative,.multiple 3 (-1),.negative,.multiple 8 (-1),.negative,.multiple 57 1,.multiple 48 1,.multiple 98 (-1),.negative,
.multiple 82 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 69 (-1),.negative,.multiple 28 (-1),.negative,.positive,.positive,
.multiple 30 (-1),.negative,.multiple 1 (-1),.negative,.multiple 26 1,.multiple 20 1,.multiple 59 (-1),.negative,.positive,.positive,.multiple 27 (-1),.negative,
.positive,.positive,.negative,.negative,.multiple 25 1,.multiple 22 1,.multiple 18 1,.multiple 13 1,.multiple 55 1,.multiple 51 1,.multiple 99 (-1),.negative,
.multiple 83 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 89 (-1),.negative,.multiple 79 (-1),.negative,.multiple 32 (-1),.negative,
.multiple 3 (-1),.negative,.multiple 8 (-1),.negative,.multiple 19 1,.multiple 11 1,.multiple 57 1,.multiple 48 1,.multiple 98 (-1),.negative,.multiple 82 (-1),.negative,
.positive,.positive,.positive,.positive,.positive,.positive,.multiple 30 (-1),.negative,.multiple 1 (-1),.negative,.multiple 26 1,.multiple 20 1,
.multiple 58 1,.multiple 45 1,.multiple 59 (-1),.negative,.positive,.positive,.multiple 69 (-1),.multiple 109 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 70 1,.multiple 78 (-1),.multiple 105 1,.multiple 0 (-1),.multiple 76 (-1),.multiple 76 1,.multiple 74 (-1),.multiple 108 1,.multiple 68 (-1),.multiple 121 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 126 (-1),.multiple 72 1,.multiple 120 (-1),.multiple 73 1,
.multiple 75 1,.multiple 75 1,.multiple 118 (-1),.multiple 107 1,.multiple 104 (-1),.multiple 119 1,.multiple 67 (-1),.multiple 127 1,.multiple 129 (-1),.multiple 66 1,.multiple 71 1,.multiple 71 1,
.multiple 125 (-1),.multiple 103 1,.multiple 106 1,.multiple 106 1,.multiple 61 (-1),.negative,.multiple 114 (-1),.negative,.multiple 48 (-1),.multiple 64 (-1),.multiple 42 (-1),.multiple 50 (-1),
.negative,.negative,.negative,.negative,.multiple 96 1,.multiple 96 1,.multiple 115 1,.multiple 117 1,.negative,.negative,.multiple 100 1,.multiple 100 1,
.multiple 123 1,.positive,.positive,.positive,.positive,.negative,.multiple 46 (-1),.negative,.multiple 91 (-1),.negative,.multiple 36 (-1),.multiple 65 (-1),
.multiple 80 (-1),.negative,.multiple 4 (-1),.negative,.multiple 124 1,.multiple 124 1,.multiple 128 1,.positive,.multiple 60 (-1),.negative,.positive,.negative,
.positive,.positive,.multiple 44 (-1),.negative,.multiple 39 (-1),.negative,.multiple 35 (-1),.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.negative,.multiple 94 1,.negative,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 93 (-1),.multiple 43 (-1),.negative,.negative,.multiple 56 (-1),.multiple 56 (-1),
.multiple 38 (-1),.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 62 1,
.multiple 80 (-1),.negative,.multiple 75 (-1),.negative,.multiple 37 (-1),.multiple 37 (-1),.multiple 34 (-1),.positive,.positive,.negative,.positive,.negative,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.negative,.multiple 69 (-1),.negative,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 2 1,.multiple 9 1,.negative,.negative,.multiple 5 1,.multiple 5 1,
.multiple 110 1,.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 97 1,
.multiple 122 (-1),.negative,.multiple 116 (-1),.negative,.multiple 81 1,.multiple 81 1,.multiple 111 1,.positive,.multiple 95 (-1),.negative,.multiple 47 (-1),.negative,
.positive,.positive,.multiple 44 (-1),.negative,.positive,.negative,.positive,.multiple 41 1,.multiple 92 (-1),.negative,.positive,.positive,
.multiple 40 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_16_2.linear,PascalFifth_16_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 16) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_16_2.nonnegative x hx

#print axioms control

end PascalWiring_16_2
