import Pascal199Case_22_3

import Pascal199Observable

namespace Pascal199Wiring_22_3

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,0],![0,1,-1,0],![0,1,-1,1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,0],![0,2,2,-1],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,-1,0],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,0],![1,1,-1,0],![1,1,1,-2],![1,1,1,-1],![1,2,-1,0],![1,2,2,-1],![2,-2,-5,-3],![2,-1,-4,-2],![2,-1,-3,-2],![2,-1,-2,0],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,1,0],![2,0,-3,0],![2,0,-1,-1],![2,0,0,-1],![2,0,1,-1],![2,1,-2,0],![2,1,1,-2],![2,2,-1,0],![2,2,2,-1],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,1,-2],![3,2,-1,0],![3,2,2,-1],![4,-1,-4,-3],![4,0,-3,-2],![4,0,-1,-2],![4,1,-2,-1],![4,1,-2,0],![4,1,-1,0],![4,1,1,-2],![4,1,1,-1],![4,2,2,-1],![5,2,-1,0],![5,2,2,-1],![6,1,-2,-2],![6,1,-1,-2],![6,2,1,-1],![8,2,-1,-2],![10,4,1,-1]]

def wires : List Source := [
.positive,.negative,.multiple 11 (-1),.negative,.positive,.multiple 36 1,.positive,.multiple 35 1,.positive,.multiple 58 1,.multiple 77 (-1),.negative,
.multiple 66 (-1),.negative,.multiple 38 (-1),.multiple 38 (-1),.multiple 6 (-1),.multiple 3 (-1),.multiple 4 (-1),.multiple 4 (-1),.multiple 47 1,.positive,.multiple 32 (-1),.negative,
.positive,.positive,.multiple 45 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 56 1,
.multiple 73 (-1),.negative,.multiple 64 (-1),.negative,.multiple 23 1,.multiple 23 1,.multiple 48 1,.positive,.multiple 61 (-1),.negative,.multiple 44 (-1),.negative,
.multiple 19 (-1),.negative,.positive,.positive,.multiple 9 (-1),.negative,.positive,.negative,.multiple 43 (-1),.negative,.positive,.positive,
.multiple 8 (-1),.negative,.positive,.positive,.multiple 46 (-1),.negative,.positive,.negative,.positive,.multiple 36 1,.positive,.multiple 35 1,
.positive,.multiple 58 1,.multiple 75 (-1),.negative,.multiple 66 (-1),.negative,.multiple 12 1,.positive,.multiple 22 1,.positive,.multiple 47 1,.positive,
.multiple 62 (-1),.negative,.multiple 32 (-1),.negative,.multiple 45 (-1),.negative,.multiple 20 (-1),.negative,.multiple 10 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 31 1,.positive,.multiple 30 1,.positive,.multiple 56 1,.multiple 64 (-1),.negative,.multiple 48 1,.positive,
.positive,.positive,.positive,.positive,.multiple 9 (-1),.negative,.positive,.multiple 18 1,.multiple 43 (-1),.negative,.multiple 8 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 24 1,.multiple 21 1,.multiple 14 1,.multiple 11 1,.multiple 49 1,.multiple 46 1,.multiple 76 (-1),.negative,
.multiple 60 (-1),.negative,.multiple 13 (-1),.multiple 13 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 29 (-1),.negative,
.positive,.positive,.multiple 57 (-1),.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 5 (-1),.negative,.multiple 50 1,.multiple 42 1,
.multiple 71 (-1),.negative,.multiple 59 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 63 (-1),.negative,.multiple 55 (-1),.negative,
.multiple 28 (-1),.negative,.positive,.positive,.multiple 33 (-1),.negative,.multiple 0 (-1),.negative,.multiple 51 (-1),.negative,.positive,.positive,
.multiple 27 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 24 1,.multiple 21 1,.multiple 14 1,.multiple 11 1,
.multiple 49 1,.multiple 46 1,.multiple 72 (-1),.negative,.multiple 60 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 65 (-1),.negative,.multiple 29 (-1),.negative,.multiple 57 (-1),.negative,.multiple 34 (-1),.negative,.multiple 37 (-1),.negative,.multiple 1 (-1),.negative,
.multiple 5 (-1),.negative,.multiple 25 1,.multiple 17 1,.multiple 15 1,.multiple 7 1,.multiple 50 1,.multiple 42 1,.multiple 59 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 33 (-1),.negative,.multiple 26 1,.multiple 16 1,.multiple 51 (-1),.negative,.multiple 27 (-1),.negative,
.positive,.negative,.multiple 55 (-1),.negative,.positive,.multiple 53 1,.positive,.multiple 44 1,.positive,.multiple 74 1,.multiple 82 (-1),.negative,
.multiple 80 (-1),.negative,.multiple 54 (-1),.multiple 54 (-1),.multiple 2 1,.positive,.positive,.positive,.positive,.positive,.multiple 52 (-1),.negative,
.positive,.positive,.multiple 70 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 69 1,
.multiple 81 (-1),.negative,.multiple 79 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 78 (-1),.negative,.multiple 68 (-1),.negative,
.multiple 41 (-1),.negative,.positive,.positive,.multiple 40 (-1),.negative,.positive,.negative,.multiple 67 (-1),.negative,.positive,.positive,
.multiple 39 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_22_3.linear,Pascal199Case_22_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 22) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_22_3.nonnegative x hx

#print axioms control

end Pascal199Wiring_22_3
