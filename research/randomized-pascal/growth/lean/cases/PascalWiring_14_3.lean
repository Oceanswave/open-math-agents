import PascalFifth_14_3

import PascalOneFifth

namespace PascalWiring_14_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,0,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,0],![0,2,1,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,0,0],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-2,-1,2],![2,-2,0,3],![2,-1,-3,-3],![2,-1,-3,0],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,0,0],![2,-1,0,2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,3],![2,-1,2,0],![2,-1,2,2],![2,0,-3,-3],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,0],![2,1,-2,-2],![2,1,-2,0],![2,1,-1,-1],![2,2,-1,-1],![2,2,-1,0],![2,3,-1,-3],![2,3,0,-2],![2,4,0,-3],![2,4,1,-2],![3,0,-2,-2],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,0],![3,1,-1,-1],![3,1,-1,0],![3,2,-1,-1],![3,2,-1,0],![4,-1,0,3],![4,0,-1,1],![4,1,-2,-2],![4,1,-2,0],![4,1,-1,-1],![4,1,-1,0],![4,2,-1,-1],![4,2,-1,0],![4,3,-1,-2],![4,5,0,-3],![4,5,1,-2],![5,2,-1,-1],![5,2,-1,0],![6,5,0,-2],![6,5,1,-1],![8,6,1,-1],![8,7,1,-2],![10,8,2,-1]]

def wires : List Source := [
.positive,.negative,.multiple 19 (-1),.negative,.positive,.multiple 34 1,.positive,.multiple 60 1,.multiple 85 (-1),.negative,.multiple 80 (-1),.negative,
.multiple 36 (-1),.multiple 36 (-1),.multiple 9 (-1),.multiple 2 (-1),.multiple 70 (-1),.negative,.multiple 5 (-1),.multiple 5 (-1),.multiple 47 1,.positive,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 57 1,.multiple 76 (-1),.negative,.multiple 68 (-1),.negative,
.multiple 27 1,.multiple 27 1,.multiple 50 1,.positive,.multiple 42 (-1),.negative,.multiple 24 (-1),.negative,.positive,.positive,.multiple 16 (-1),.negative,
.positive,.negative,.positive,.multiple 23 1,.multiple 40 (-1),.negative,.positive,.positive,.multiple 14 (-1),.negative,.positive,.positive,
.positive,.negative,.positive,.multiple 34 1,.positive,.multiple 33 1,.positive,.multiple 60 1,.multiple 80 (-1),.negative,.multiple 72 (-1),.negative,
.multiple 20 1,.positive,.multiple 47 1,.positive,.multiple 67 (-1),.negative,.multiple 44 (-1),.negative,.multiple 18 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 30 1,.positive,.multiple 57 1,.multiple 76 (-1),.negative,.multiple 68 (-1),.negative,.multiple 50 1,.positive,
.positive,.positive,.positive,.positive,.multiple 16 (-1),.negative,.positive,.negative,.positive,.multiple 23 1,.positive,.multiple 53 1,
.multiple 40 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 26 1,.multiple 43 1,.multiple 45 1,.negative,.multiple 84 (-1),
.negative,.multiple 77 (-1),.multiple 17 (-1),.multiple 17 (-1),.positive,.positive,.negative,.multiple 69 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 8 (-1),.multiple 41 1,.multiple 48 1,.negative,.multiple 75 (-1),
.negative,.multiple 65 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 56 (-1),.negative,.multiple 31 (-1),.positive,.positive,
.negative,.multiple 32 (-1),.negative,.multiple 1 (-1),.multiple 22 1,.multiple 28 1,.negative,.multiple 52 (-1),.positive,.positive,.negative,.multiple 29 (-1),
.positive,.positive,.negative,.negative,.multiple 25 1,.multiple 26 1,.multiple 15 1,.multiple 19 1,.multiple 43 1,.multiple 45 1,.negative,.multiple 77 (-1),
.negative,.multiple 66 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 71 (-1),.negative,.multiple 59 (-1),.negative,.multiple 35 (-1),
.negative,.multiple 4 (-1),.negative,.multiple 8 (-1),.multiple 13 1,.multiple 21 1,.multiple 41 1,.multiple 48 1,.negative,.multiple 75 (-1),.negative,.multiple 65 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 32 (-1),.negative,.multiple 1 (-1),.multiple 22 1,.multiple 28 1,
.multiple 39 1,.multiple 51 1,.negative,.multiple 52 (-1),.negative,.negative,.negative,.negative,.multiple 58 1,.multiple 55 1,.multiple 79 1,.multiple 78 1,
.negative,.multiple 90 (-1),.negative,.multiple 88 (-1),.multiple 54 (-1),.multiple 54 (-1),.positive,.positive,.negative,.multiple 87 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 6 1,.multiple 6 (-1),.multiple 3 1,.multiple 10 (-1),.multiple 0 1,.multiple 12 (-1),.multiple 81 1,.multiple 74 1,
.negative,.multiple 89 (-1),.negative,.multiple 86 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 83 (-1),.multiple 46 (-1),.multiple 62 (-1),
.positive,.positive,.multiple 49 (-1),.multiple 64 (-1),.multiple 7 1,.multiple 11 (-1),.multiple 61 1,.multiple 37 1,.multiple 73 (-1),.multiple 82 (-1),.positive,.positive,
.multiple 38 (-1),.multiple 63 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_14_3.linear,PascalFifth_14_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 14) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_14_3.nonnegative x hx

#print axioms control

end PascalWiring_14_3
