import PascalFifth_1_3

import PascalOneFifth

namespace PascalWiring_1_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-2],![0,1,-1,-1],![0,1,-1,1],![0,2,-1,-1],![1,-2,-3,-3],![1,-2,-2,-2],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,2,2],![1,0,-3,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-1],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,2,-1],![1,2,-1,-1],![2,-1,-5,-2],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-2,-2],![2,-1,-1,-1],![2,-1,1,1],![2,-1,2,2],![2,0,-4,-1],![2,0,-3,-3],![2,0,-3,-1],![2,0,1,-1],![2,1,-2,-2],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![3,0,-1,-1],![3,1,-2,-2],![3,1,-1,-1],![3,2,-1,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-1],![4,1,-3,-1],![4,1,-2,-2],![4,1,0,-1],![4,1,1,-1],![4,2,-1,-1],![4,3,-1,1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,-1,-1],![5,5,2,-1],![6,4,-1,1],![8,5,-1,1]]

def wires : List Source := [
.negative,.positive,.negative,.multiple 10 (-1),.multiple 22 1,.positive,.multiple 43 1,.positive,.negative,.multiple 68 (-1),.negative,.multiple 63 (-1),
.multiple 28 (-1),.multiple 28 (-1),.multiple 3 (-1),.multiple 6 (-1),.negative,.multiple 51 (-1),.multiple 4 (-1),.multiple 4 (-1),.positive,.multiple 34 1,.positive,.positive,
.negative,.positive,.negative,.positive,.negative,.positive,.multiple 40 1,.positive,.negative,.multiple 60 (-1),.negative,.multiple 50 (-1),
.multiple 14 1,.multiple 14 1,.positive,.multiple 35 1,.negative,.multiple 32 (-1),.negative,.multiple 13 (-1),.positive,.positive,.negative,.multiple 8 (-1),
.negative,.positive,.multiple 12 1,.positive,.negative,.multiple 31 (-1),.positive,.positive,.negative,.multiple 7 (-1),.positive,.positive,
.negative,.positive,.multiple 22 1,.positive,.multiple 17 1,.positive,.multiple 43 1,.positive,.negative,.multiple 63 (-1),.negative,.multiple 52 (-1),
.positive,.multiple 11 1,.positive,.multiple 34 1,.negative,.multiple 49 (-1),.negative,.multiple 33 (-1),.negative,.multiple 9 (-1),.negative,.positive,
.negative,.positive,.multiple 15 1,.positive,.multiple 40 1,.positive,.negative,.multiple 60 (-1),.negative,.multiple 50 (-1),.positive,.multiple 35 1,
.positive,.positive,.positive,.positive,.negative,.multiple 8 (-1),.negative,.positive,.multiple 12 1,.positive,.multiple 37 1,.positive,
.negative,.multiple 31 (-1),.positive,.positive,.multiple 26 (-1),.multiple 17 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 48 1,.multiple 42 1,
.multiple 57 1,.multiple 54 1,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 21 1,.multiple 21 1,.multiple 47 1,.multiple 41 1,.negative,.multiple 45 (-1),.negative,.multiple 23 (-1),.multiple 56 1,.multiple 56 1,
.negative,.multiple 19 (-1),.multiple 2 (-1),.positive,.multiple 24 1,.positive,.negative,.multiple 46 (-1),.multiple 65 1,.multiple 65 1,.negative,.multiple 20 (-1),
.multiple 69 1,.multiple 69 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 25 1,.multiple 16 1,.multiple 48 1,.multiple 42 1,.negative,.negative,.negative,.multiple 44 (-1),.multiple 27 (-1),.multiple 18 (-1),
.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 47 1,.multiple 41 1,.multiple 55 1,.multiple 53 1,.multiple 67 1,.multiple 66 1,.negative,.multiple 19 (-1),.multiple 2 (-1),.positive,.multiple 24 1,.positive,
.positive,.positive,.negative,.multiple 46 (-1),.negative,.positive,.negative,.multiple 32 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 5 (-1),.negative,.negative,.negative,.negative,.negative,
.positive,.multiple 61 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 64 1,.positive,
.negative,.multiple 71 (-1),.negative,.multiple 70 (-1),.multiple 39 1,.multiple 39 1,.positive,.multiple 62 1,.negative,.multiple 59 (-1),.negative,.multiple 38 (-1),
.positive,.positive,.negative,.multiple 30 (-1),.negative,.positive,.multiple 36 1,.positive,.negative,.multiple 58 (-1),.positive,.positive,
.negative,.multiple 29 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_1_3.linear,PascalFifth_1_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 1) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_1_3.nonnegative x hx

#print axioms control

end PascalWiring_1_3
