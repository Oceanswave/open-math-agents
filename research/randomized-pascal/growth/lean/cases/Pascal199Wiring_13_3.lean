import Pascal199Case_13_3

import Pascal199Observable

namespace Pascal199Wiring_13_3

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-2],![0,1,-1,-1],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-1],![0,2,0,-1],![0,2,2,-1],![1,-2,-3,-3],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,-1],![1,-2,0,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-2,-2],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,1],![1,-1,2,2],![1,0,-3,-3],![1,0,-2,-2],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-2],![1,1,1,-2],![1,1,1,-1],![1,2,-1,-1],![1,2,2,-1],![2,-2,1,-2],![2,-1,-3,-3],![2,-1,-2,-2],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,0],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,2,2],![2,0,-3,-3],![2,0,0,-3],![2,1,-2,-2],![2,1,1,-2],![2,2,-1,-1],![2,2,2,-1],![2,3,1,-1],![3,0,-2,-2],![3,0,-1,-1],![3,0,0,-2],![3,0,0,-1],![3,1,-2,-2],![3,1,-1,-1],![3,1,1,-2],![3,2,-1,-1],![3,2,2,-1],![4,-1,2,-1],![4,0,2,-1],![4,1,-2,-2],![4,1,-1,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,2,-1,-1],![4,3,2,-1],![4,4,2,-1],![5,2,-1,-1],![5,2,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 22 1,.multiple 23 1,.multiple 11 1,.multiple 13 1,.multiple 43 1,.multiple 44 1,.negative,.multiple 78 (-1),
.negative,.multiple 61 (-1),.multiple 12 (-1),.multiple 12 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 33 (-1),
.positive,.positive,.negative,.multiple 56 (-1),.negative,.positive,.negative,.multiple 5 (-1),.negative,.multiple 8 (-1),.multiple 42 1,.multiple 45 1,
.negative,.multiple 71 (-1),.negative,.multiple 60 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 64 (-1),.negative,.multiple 54 (-1),
.negative,.multiple 32 (-1),.positive,.positive,.negative,.multiple 35 (-1),.negative,.multiple 4 (-1),.negative,.multiple 52 (-1),.positive,.positive,
.negative,.multiple 31 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 22 1,.multiple 23 1,.multiple 11 1,.multiple 13 1,
.multiple 43 1,.multiple 44 1,.negative,.multiple 72 (-1),.negative,.multiple 61 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 66 (-1),.negative,.multiple 33 (-1),.negative,.multiple 56 (-1),.negative,.multiple 36 (-1),.negative,.multiple 38 (-1),.negative,.multiple 5 (-1),
.negative,.multiple 8 (-1),.multiple 21 1,.multiple 24 1,.multiple 10 1,.multiple 14 1,.multiple 42 1,.multiple 45 1,.negative,.multiple 60 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 35 (-1),.multiple 20 1,.multiple 25 1,.negative,.multiple 52 (-1),.negative,.multiple 31 (-1),
.positive,.positive,.multiple 34 (-1),.multiple 11 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 53 1,.multiple 41 1,.negative,.negative,
.multiple 65 1,.multiple 59 1,.negative,.multiple 46 (-1),.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 18 1,.multiple 18 1,.multiple 51 1,.multiple 40 1,.negative,.negative,.negative,.multiple 49 (-1),
.negative,.multiple 27 (-1),.multiple 63 1,.multiple 63 1,.negative,.multiple 16 (-1),.multiple 6 (-1),.positive,.negative,.multiple 50 (-1),.multiple 69 1,.multiple 69 1,
.negative,.multiple 17 (-1),.multiple 77 1,.multiple 77 1,.multiple 55 (-1),.multiple 43 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 29 1,.multiple 9 1,.multiple 30 1,.multiple 19 1,.multiple 53 1,.multiple 41 1,
.negative,.negative,.negative,.negative,.negative,.multiple 46 (-1),.negative,.multiple 26 (-1),.multiple 37 (-1),.multiple 15 (-1),.multiple 1 (-1),.positive,
.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 51 1,.multiple 40 1,
.multiple 62 1,.multiple 58 1,.multiple 74 1,.multiple 70 1,.negative,.multiple 16 (-1),.multiple 28 1,.positive,.negative,.multiple 50 (-1),.negative,.multiple 17 (-1),
.negative,.positive,.negative,.multiple 54 (-1),.positive,.positive,.multiple 49 1,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.multiple 7 1,.multiple 2 1,.multiple 3 1,.multiple 3 1,.positive,.multiple 75 1,.negative,.negative,
.positive,.positive,.negative,.multiple 73 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 57 1,.multiple 57 1,.positive,.multiple 76 1,.negative,.negative,.negative,.multiple 68 (-1),
.negative,.multiple 48 (-1),.positive,.positive,.negative,.multiple 47 (-1),.negative,.positive,.negative,.multiple 67 (-1),.positive,.positive,
.negative,.multiple 39 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_13_3.linear,Pascal199Case_13_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 13) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_13_3.nonnegative x hx

#print axioms control

end Pascal199Wiring_13_3
