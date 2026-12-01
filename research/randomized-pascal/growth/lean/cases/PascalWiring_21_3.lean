import PascalFifth_21_3

import PascalOneFifth

namespace PascalWiring_21_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,0],![0,1,-1,0],![0,1,0,-2],![0,1,0,-1],![0,2,-1,0],![0,2,0,-1],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,2,-1],![1,2,-1,0],![2,-1,-3,0],![2,-1,-2,0],![2,-1,0,0],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,0],![2,-1,2,0],![2,0,-3,0],![2,0,1,-3],![2,0,1,-2],![2,1,-2,0],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,1,-1],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,1,-1,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-1],![3,3,2,-1],![4,1,-2,0],![4,1,-1,0],![4,1,2,-3],![4,1,2,-2],![4,2,-1,0],![4,3,2,-2],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,-1,0],![5,5,2,-1],![6,4,3,-2],![6,4,3,-1],![8,5,4,-2],![8,6,4,-1],![10,7,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 24 1,.multiple 46 1,.multiple 45 1,.multiple 73 (-1),.negative,.multiple 70 (-1),.negative,
.multiple 20 (-1),.multiple 20 (-1),.positive,.positive,.multiple 61 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.negative,.multiple 47 1,.multiple 44 1,.multiple 69 (-1),.negative,.multiple 59 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 50 (-1),.negative,.multiple 28 (-1),.negative,.positive,.positive,.multiple 29 (-1),.negative,
.multiple 0 (-1),.negative,.multiple 26 1,.multiple 23 1,.multiple 49 (-1),.negative,.positive,.positive,.multiple 27 (-1),.negative,.positive,.positive,
.negative,.negative,.multiple 25 1,.multiple 24 1,.multiple 21 1,.multiple 19 1,.multiple 46 1,.multiple 45 1,.multiple 70 (-1),.negative,.multiple 60 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 62 (-1),.negative,.multiple 52 (-1),.negative,.multiple 30 (-1),.negative,.multiple 1 (-1),.negative,
.multiple 2 (-1),.negative,.multiple 22 1,.multiple 18 1,.multiple 47 1,.multiple 44 1,.multiple 69 (-1),.negative,.multiple 59 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 29 (-1),.negative,.multiple 0 (-1),.negative,.multiple 26 1,.multiple 23 1,.multiple 48 1,.multiple 43 1,
.multiple 49 (-1),.negative,.positive,.positive,.multiple 10 (-1),.multiple 21 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 42 1,
.multiple 55 1,.multiple 58 1,.positive,.negative,.positive,.multiple 4 (-1),.positive,.multiple 3 (-1),.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 14 1,.multiple 14 1,.multiple 32 1,.multiple 39 1,.multiple 37 (-1),.negative,.multiple 15 (-1),.negative,.multiple 57 1,.multiple 57 1,
.multiple 12 (-1),.negative,.positive,.multiple 7 (-1),.positive,.multiple 16 1,.multiple 38 (-1),.negative,.multiple 63 1,.multiple 63 1,.multiple 13 (-1),.negative,
.multiple 72 1,.multiple 72 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 9 1,.multiple 17 1,.multiple 33 1,.multiple 42 1,.negative,.negative,.multiple 34 (-1),.negative,.multiple 11 (-1),.multiple 31 (-1),
.positive,.multiple 4 (-1),.positive,.multiple 3 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 32 1,.multiple 39 1,.multiple 54 1,.multiple 56 1,.multiple 64 1,.multiple 67 1,.multiple 12 (-1),.negative,.positive,.multiple 7 (-1),.positive,.multiple 16 1,
.positive,.positive,.multiple 38 (-1),.negative,.positive,.negative,.multiple 37 (-1),.negative,.positive,.multiple 51 1,.positive,.multiple 71 1,
.multiple 78 (-1),.negative,.multiple 77 (-1),.negative,.multiple 53 (-1),.multiple 53 (-1),.multiple 8 (-1),.multiple 5 (-1),.multiple 75 (-1),.negative,.multiple 6 (-1),.multiple 6 (-1),
.positive,.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 68 1,
.multiple 76 (-1),.negative,.multiple 74 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 66 (-1),.negative,.multiple 41 (-1),.negative,
.positive,.positive,.multiple 36 (-1),.negative,.positive,.negative,.positive,.multiple 40 1,.multiple 65 (-1),.negative,.positive,.positive,
.multiple 35 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_21_3.linear,PascalFifth_21_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 21) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_21_3.nonnegative x hx

#print axioms control

end PascalWiring_21_3
