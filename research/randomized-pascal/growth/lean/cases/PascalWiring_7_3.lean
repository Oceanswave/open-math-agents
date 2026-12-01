import PascalFifth_7_3

import PascalOneFifth

namespace PascalWiring_7_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-2],![0,1,-1,-2],![0,1,-1,-1],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,1,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,0,-3],![1,1,-2,-2],![1,1,1,-2],![1,2,-1,-1],![1,2,2,-1],![2,-2,-5,-2],![2,-2,-4,-1],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-3,-1],![2,-1,-2,-2],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,1,1],![2,-1,2,2],![2,0,-3,-3],![2,0,0,-3],![2,1,-2,-2],![2,1,1,-2],![2,2,-1,-1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-1,-1],![3,1,1,-2],![3,1,1,-1],![3,2,-1,-1],![3,2,2,-1],![4,-1,-4,-1],![4,0,-3,-1],![4,0,-1,1],![4,1,-2,-2],![4,1,-1,-1],![4,1,1,-2],![4,1,1,-1],![4,2,2,-1],![4,3,0,-1],![4,4,1,-1],![5,2,-1,-1],![5,2,2,-1],![6,1,-1,1],![8,2,-1,1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 20 1,.multiple 23 1,.multiple 40 1,.multiple 44 1,.negative,.multiple 72 (-1),.negative,.multiple 66 (-1),
.multiple 15 (-1),.multiple 15 (-1),.positive,.positive,.negative,.multiple 57 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.positive,.negative,.multiple 2 (-1),.negative,.multiple 6 (-1),.multiple 37 1,.multiple 45 1,.negative,.multiple 65 (-1),.negative,.multiple 53 (-1),
.positive,.positive,.positive,.positive,.negative,.multiple 49 (-1),.negative,.multiple 26 (-1),.positive,.positive,.negative,.multiple 28 (-1),
.negative,.multiple 0 (-1),.multiple 18 1,.multiple 24 1,.negative,.multiple 47 (-1),.positive,.positive,.negative,.multiple 25 (-1),.positive,.positive,
.negative,.negative,.multiple 20 1,.multiple 23 1,.multiple 11 1,.multiple 16 1,.multiple 40 1,.multiple 44 1,.negative,.multiple 66 (-1),.negative,.multiple 54 (-1),
.positive,.positive,.positive,.positive,.negative,.multiple 60 (-1),.negative,.multiple 51 (-1),.negative,.multiple 30 (-1),.negative,.multiple 2 (-1),
.negative,.multiple 6 (-1),.multiple 9 1,.multiple 17 1,.multiple 37 1,.multiple 45 1,.negative,.multiple 65 (-1),.negative,.multiple 53 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 28 (-1),.negative,.multiple 0 (-1),.multiple 18 1,.multiple 24 1,.multiple 35 1,.multiple 46 1,
.negative,.multiple 47 (-1),.positive,.positive,.multiple 29 (-1),.multiple 11 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 50 1,.multiple 39 1,
.multiple 61 1,.multiple 56 1,.negative,.positive,.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 19 1,.multiple 19 1,.multiple 48 1,.multiple 38 1,.negative,.multiple 42 (-1),.negative,.multiple 21 (-1),.multiple 59 1,.multiple 59 1,
.negative,.multiple 13 (-1),.multiple 8 (-1),.positive,.multiple 22 1,.positive,.negative,.multiple 43 (-1),.multiple 67 1,.multiple 67 1,.negative,.multiple 14 (-1),
.multiple 73 1,.multiple 73 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 27 1,.multiple 10 1,.multiple 50 1,.multiple 39 1,.negative,.negative,.negative,.multiple 41 (-1),.multiple 31 (-1),.multiple 12 (-1),
.multiple 5 (-1),.positive,.multiple 4 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 48 1,.multiple 38 1,.multiple 58 1,.multiple 55 1,.multiple 69 1,.multiple 68 1,.negative,.multiple 13 (-1),.multiple 8 (-1),.positive,.multiple 22 1,.positive,
.positive,.positive,.negative,.multiple 43 (-1),.negative,.positive,.negative,.multiple 49 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 7 1,.multiple 1 1,.negative,.negative,.multiple 3 1,.multiple 3 1,
.positive,.multiple 70 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 64 1,.positive,
.negative,.multiple 75 (-1),.negative,.multiple 74 (-1),.multiple 52 1,.multiple 52 1,.positive,.multiple 71 1,.negative,.multiple 63 (-1),.negative,.multiple 36 (-1),
.positive,.positive,.negative,.multiple 34 (-1),.negative,.positive,.multiple 33 1,.positive,.negative,.multiple 62 (-1),.positive,.positive,
.negative,.multiple 32 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_7_3.linear,PascalFifth_7_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 7) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_7_3.nonnegative x hx

#print axioms control

end PascalWiring_7_3
