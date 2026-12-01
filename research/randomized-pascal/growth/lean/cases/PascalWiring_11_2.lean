import PascalFifth_11_2

import PascalOneFifth

namespace PascalWiring_11_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-2,1],![0,1,-1,1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,0],![0,2,-1,2],![0,2,0,-1],![0,2,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,-3],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-4],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,2,-2],![2,-1,2,1],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,0,-3],![2,0,1,-4],![2,0,1,-2],![2,0,2,-1],![2,0,3,-1],![2,1,-2,1],![2,1,-1,1],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-1],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,2],![4,1,0,-1],![4,1,1,-2],![4,1,2,-3],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,2,-1],![4,3,1,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,2,-1],![5,5,2,-1],![6,3,1,-2],![6,3,3,-2],![6,4,1,-2],![6,4,2,-1],![6,4,3,-2],![6,5,2,-1],![6,5,3,-1],![8,5,2,-2],![8,5,3,-1],![8,5,4,-1],![8,6,3,-1],![8,6,4,-1],![10,7,4,-1],![10,7,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 30 (-1),.multiple 22 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 76 1,.multiple 71 1,.multiple 89 1,.multiple 86 1,
.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 26 1,.multiple 26 1,.multiple 75 1,.multiple 70 1,.negative,.multiple 73 (-1),.negative,.multiple 27 (-1),.multiple 88 1,.multiple 88 1,.negative,.multiple 24 (-1),
.multiple 2 (-1),.positive,.multiple 28 1,.positive,.negative,.multiple 74 (-1),.multiple 107 1,.multiple 107 1,.negative,.multiple 25 (-1),.multiple 111 1,.multiple 111 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 29 1,.multiple 21 1,.multiple 76 1,.multiple 71 1,.negative,.negative,.negative,.multiple 72 (-1),.multiple 32 (-1),.multiple 23 (-1),.multiple 1 (-1),.positive,
.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 75 1,.multiple 70 1,
.multiple 87 1,.multiple 85 1,.multiple 109 1,.multiple 108 1,.negative,.multiple 24 (-1),.multiple 2 (-1),.positive,.multiple 28 1,.positive,.positive,.positive,
.negative,.multiple 74 (-1),.positive,.negative,.multiple 15 (-1),.negative,.positive,.multiple 31 1,.positive,.multiple 78 1,.multiple 110 (-1),.negative,
.multiple 103 (-1),.negative,.multiple 33 (-1),.multiple 33 (-1),.multiple 11 (-1),.multiple 6 (-1),.multiple 83 (-1),.negative,.multiple 7 (-1),.multiple 7 (-1),.multiple 42 1,.positive,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 68 1,.multiple 96 (-1),.negative,
.multiple 82 (-1),.negative,.multiple 19 1,.multiple 19 1,.multiple 43 1,.positive,.multiple 40 (-1),.negative,.multiple 18 (-1),.negative,.positive,.positive,
.multiple 13 (-1),.negative,.positive,.negative,.positive,.multiple 17 1,.multiple 39 (-1),.negative,.positive,.positive,.multiple 12 (-1),.negative,
.positive,.positive,.positive,.negative,.positive,.multiple 31 1,.positive,.multiple 30 1,.positive,.multiple 78 1,.multiple 103 (-1),.negative,
.multiple 84 (-1),.negative,.multiple 16 1,.positive,.multiple 42 1,.positive,.multiple 81 (-1),.negative,.multiple 41 (-1),.negative,.multiple 14 (-1),.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 20 1,.positive,.multiple 68 1,.multiple 96 (-1),.negative,.multiple 82 (-1),.negative,
.multiple 43 1,.positive,.positive,.positive,.positive,.positive,.multiple 13 (-1),.negative,.positive,.negative,.positive,.multiple 17 1,
.positive,.multiple 59 1,.multiple 39 (-1),.negative,.positive,.positive,.multiple 40 (-1),.multiple 108 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 44 1,.multiple 79 (-1),.positive,.multiple 3 (-1),.multiple 66 (-1),.multiple 66 1,.multiple 58 (-1),.multiple 104 1,.multiple 38 (-1),.multiple 117 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 120 (-1),.multiple 53 1,.multiple 115 (-1),.multiple 55 1,
.positive,.positive,.multiple 112 (-1),.multiple 100 1,.multiple 92 (-1),.multiple 114 1,.multiple 36 (-1),.multiple 122 1,.multiple 124 (-1),.multiple 34 1,.multiple 52 1,.multiple 52 1,
.multiple 119 (-1),.multiple 90 1,.positive,.positive,.multiple 69 (-1),.negative,.multiple 113 (-1),.negative,.multiple 68 (-1),.multiple 77 (-1),.multiple 67 (-1),.multiple 76 (-1),
.negative,.negative,.negative,.negative,.multiple 105 1,.multiple 105 1,.multiple 116 1,.multiple 118 1,.negative,.negative,.multiple 106 1,.multiple 106 1,
.multiple 121 1,.positive,.positive,.positive,.positive,.negative,.multiple 61 (-1),.negative,.multiple 97 (-1),.negative,.multiple 60 (-1),.multiple 80 (-1),
.multiple 50 (-1),.negative,.multiple 10 1,.negative,.multiple 123 1,.multiple 123 1,.multiple 125 1,.positive,.multiple 49 (-1),.negative,.positive,.negative,
.positive,.positive,.multiple 48 (-1),.negative,.multiple 47 (-1),.negative,.multiple 46 (-1),.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.positive,.positive,.multiple 73 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 45 (-1),.positive,.positive,.positive,.positive,.negative,.positive,.multiple 65 (-1),.positive,.multiple 64 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 50 (-1),.multiple 8 1,.multiple 37 1,.negative,.multiple 57 1,.negative,
.positive,.positive,.multiple 94 1,.negative,.positive,.multiple 102 (-1),.positive,.multiple 54 (-1),.multiple 35 1,.negative,.positive,.positive,
.multiple 91 1,.negative,.positive,.positive,.positive,.positive,.multiple 40 (-1),.multiple 73 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 95 1,.positive,.positive,.positive,.positive,.negative,.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 56 1,.multiple 56 1,.multiple 93 1,.multiple 101 1,.multiple 98 (-1),.negative,.multiple 62 (-1),.negative,
.positive,.positive,.multiple 48 (-1),.negative,.positive,.multiple 9 (-1),.positive,.multiple 63 1,.multiple 99 (-1),.negative,.positive,.positive,
.multiple 51 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_11_2.linear,PascalFifth_11_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 11) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_11_2.nonnegative x hx

#print axioms control

end PascalWiring_11_2
