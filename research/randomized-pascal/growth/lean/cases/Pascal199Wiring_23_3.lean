import Pascal199Case_23_3

import Pascal199Observable

namespace Pascal199Wiring_23_3

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,0],![0,1,0,-1],![0,2,-1,0],![0,2,1,-1],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,-1,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,0,-1],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,-1,0],![2,-1,-5,-3],![2,-1,-4,-2],![2,-1,-3,0],![2,-1,-2,0],![2,-1,-1,0],![2,-1,0,0],![2,-1,1,0],![2,-1,2,0],![2,0,-3,-2],![2,1,-2,0],![2,1,-1,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-1],![2,2,1,-2],![2,2,2,-1],![2,3,1,-1],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,2,-1],![4,1,-4,-3],![4,1,-3,-2],![4,1,-2,-1],![4,1,-2,0],![4,2,-1,0],![4,3,-1,-2],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![5,2,-1,0],![5,5,2,-1],![6,3,-2,-2],![6,4,-1,-2],![6,5,1,-1],![8,5,-1,-2],![10,7,1,-1]]

def wires : List Source := [
.positive,.negative,.multiple 25 (-1),.negative,.positive,.multiple 37 1,.positive,.multiple 36 1,.positive,.multiple 59 1,.multiple 79 (-1),.negative,
.multiple 68 (-1),.negative,.multiple 38 (-1),.multiple 38 (-1),.multiple 2 (-1),.multiple 0 (-1),.multiple 1 (-1),.multiple 1 (-1),.multiple 55 1,.positive,.multiple 35 (-1),.negative,
.positive,.positive,.multiple 53 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 58 1,
.multiple 75 (-1),.negative,.multiple 67 (-1),.negative,.multiple 32 1,.multiple 32 1,.multiple 56 1,.positive,.multiple 65 (-1),.negative,.multiple 52 (-1),.negative,
.multiple 28 (-1),.negative,.positive,.positive,.multiple 23 (-1),.negative,.positive,.negative,.multiple 51 (-1),.negative,.positive,.positive,
.multiple 22 (-1),.negative,.positive,.positive,.multiple 54 (-1),.negative,.positive,.negative,.positive,.multiple 37 1,.positive,.multiple 36 1,
.positive,.multiple 59 1,.multiple 77 (-1),.negative,.multiple 68 (-1),.negative,.multiple 26 1,.positive,.multiple 31 1,.positive,.multiple 55 1,.positive,
.multiple 66 (-1),.negative,.multiple 35 (-1),.negative,.multiple 53 (-1),.negative,.multiple 29 (-1),.negative,.multiple 24 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 34 1,.positive,.multiple 33 1,.positive,.multiple 58 1,.multiple 67 (-1),.negative,.multiple 56 1,.positive,
.positive,.positive,.positive,.positive,.multiple 23 (-1),.negative,.positive,.multiple 27 1,.multiple 51 (-1),.negative,.multiple 22 (-1),.negative,
.positive,.negative,.multiple 12 (-1),.negative,.positive,.multiple 30 1,.positive,.multiple 25 1,.positive,.multiple 54 1,.multiple 78 (-1),.negative,
.multiple 64 (-1),.negative,.multiple 39 (-1),.multiple 39 (-1),.multiple 7 (-1),.multiple 3 (-1),.multiple 5 (-1),.multiple 5 (-1),.multiple 46 1,.positive,.multiple 21 (-1),.negative,
.positive,.positive,.multiple 44 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 49 1,
.multiple 72 (-1),.negative,.multiple 63 (-1),.negative,.multiple 18 1,.multiple 18 1,.multiple 47 1,.positive,.multiple 61 (-1),.negative,.multiple 43 (-1),.negative,
.multiple 15 (-1),.negative,.positive,.positive,.multiple 10 (-1),.negative,.positive,.negative,.multiple 42 (-1),.negative,.positive,.positive,
.multiple 9 (-1),.negative,.positive,.positive,.multiple 45 (-1),.negative,.positive,.negative,.positive,.multiple 30 1,.positive,.multiple 25 1,
.positive,.multiple 54 1,.multiple 73 (-1),.negative,.multiple 64 (-1),.negative,.multiple 13 1,.positive,.multiple 17 1,.positive,.multiple 46 1,.positive,
.multiple 62 (-1),.negative,.multiple 21 (-1),.negative,.multiple 44 (-1),.negative,.multiple 16 (-1),.negative,.multiple 11 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 20 1,.positive,.multiple 19 1,.positive,.multiple 49 1,.multiple 63 (-1),.negative,.multiple 47 1,.positive,
.positive,.positive,.positive,.positive,.multiple 10 (-1),.negative,.positive,.multiple 14 1,.multiple 42 (-1),.negative,.multiple 9 (-1),.negative,
.positive,.negative,.multiple 43 (-1),.negative,.positive,.multiple 57 1,.positive,.multiple 52 1,.positive,.multiple 76 1,.multiple 84 (-1),.negative,
.multiple 82 (-1),.negative,.multiple 60 (-1),.multiple 60 (-1),.multiple 8 (-1),.multiple 4 (-1),.multiple 6 (-1),.multiple 6 (-1),.positive,.positive,.multiple 50 (-1),.negative,
.positive,.positive,.multiple 71 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 74 1,
.multiple 83 (-1),.negative,.multiple 81 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 80 (-1),.negative,.multiple 70 (-1),.negative,
.multiple 48 (-1),.negative,.positive,.positive,.multiple 41 (-1),.negative,.positive,.negative,.multiple 69 (-1),.negative,.positive,.positive,
.multiple 40 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_23_3.linear,Pascal199Case_23_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 23) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_23_3.nonnegative x hx

#print axioms control

end Pascal199Wiring_23_3
