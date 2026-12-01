import Pascal199Case_18_3

import Pascal199Observable

namespace Pascal199Wiring_18_3

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,0,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,0],![0,2,1,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,-2],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,0,0],![1,-1,1,0],![1,-1,1,1],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,0,-2,0],![1,0,-1,-1],![1,0,-1,0],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,-1],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-2,0,3],![2,-1,-3,0],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,0,0],![2,-1,0,2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,3],![2,-1,2,0],![2,0,-3,-3],![2,0,-2,-1],![2,0,-1,0],![2,1,-2,-2],![2,1,-2,0],![2,1,-1,-1],![2,2,-1,-1],![2,2,-1,0],![2,2,0,-1],![2,3,0,-2],![2,4,0,-3],![2,4,1,-2],![3,0,-2,-2],![3,0,-2,0],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,-2],![3,1,-2,0],![3,2,-1,-1],![3,2,-1,0],![4,-1,0,3],![4,0,-1,1],![4,1,-2,-2],![4,1,-2,0],![4,1,-1,-1],![4,1,-1,0],![4,2,-1,-1],![4,2,-1,0],![4,3,-1,-2],![4,5,0,-3],![4,5,1,-2],![4,5,2,-1],![5,2,-1,-1],![5,2,-1,0],![6,4,0,-1],![6,5,0,-2],![6,6,1,-2],![8,7,1,-2],![10,8,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 28 1,.multiple 26 1,.multiple 19 1,.multiple 15 1,.multiple 51 1,.multiple 49 1,.multiple 89 (-1),.negative,
.multiple 71 (-1),.negative,.multiple 17 (-1),.multiple 17 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 37 (-1),.negative,
.positive,.positive,.multiple 63 (-1),.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 8 (-1),.negative,.multiple 54 1,.multiple 47 1,
.multiple 79 (-1),.negative,.multiple 69 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 73 (-1),.negative,.multiple 60 (-1),.negative,
.multiple 35 (-1),.negative,.positive,.positive,.multiple 39 (-1),.negative,.multiple 1 (-1),.negative,.multiple 57 (-1),.negative,.positive,.positive,
.multiple 33 (-1),.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 28 1,.multiple 26 1,.multiple 19 1,.multiple 15 1,
.multiple 51 1,.multiple 49 1,.multiple 81 (-1),.negative,.multiple 71 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.multiple 75 (-1),.negative,.multiple 37 (-1),.negative,.multiple 63 (-1),.negative,.multiple 41 (-1),.negative,.multiple 43 (-1),.negative,.multiple 4 (-1),.negative,
.multiple 8 (-1),.negative,.multiple 30 1,.multiple 24 1,.multiple 21 1,.multiple 13 1,.multiple 54 1,.multiple 47 1,.multiple 69 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 39 (-1),.negative,.multiple 32 1,.multiple 22 1,.multiple 57 (-1),.negative,.multiple 33 (-1),.negative,
.negative,.positive,.negative,.multiple 19 (-1),.multiple 42 1,.positive,.multiple 40 1,.positive,.multiple 64 1,.positive,.negative,.multiple 90 (-1),
.negative,.multiple 76 (-1),.multiple 44 (-1),.multiple 44 (-1),.multiple 2 (-1),.multiple 9 (-1),.multiple 5 (-1),.multiple 5 (-1),.positive,.multiple 53 1,.negative,.multiple 38 (-1),
.positive,.positive,.negative,.multiple 50 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.multiple 61 1,.positive,
.negative,.multiple 80 (-1),.negative,.multiple 74 (-1),.multiple 31 1,.multiple 31 1,.positive,.multiple 56 1,.negative,.multiple 70 (-1),.negative,.multiple 48 (-1),
.negative,.multiple 25 (-1),.positive,.positive,.negative,.multiple 16 (-1),.negative,.positive,.negative,.multiple 46 (-1),.positive,.positive,
.negative,.multiple 14 (-1),.positive,.positive,.negative,.multiple 51 (-1),.negative,.positive,.multiple 42 1,.positive,.multiple 40 1,.positive,
.multiple 64 1,.positive,.negative,.multiple 84 (-1),.negative,.multiple 76 (-1),.positive,.multiple 20 1,.positive,.multiple 29 1,.positive,.multiple 53 1,
.negative,.multiple 72 (-1),.negative,.multiple 38 (-1),.negative,.multiple 50 (-1),.negative,.multiple 27 (-1),.negative,.multiple 18 (-1),.negative,.positive,
.negative,.positive,.multiple 36 1,.positive,.multiple 34 1,.positive,.multiple 61 1,.positive,.negative,.multiple 74 (-1),.positive,.multiple 56 1,
.positive,.positive,.positive,.positive,.negative,.multiple 16 (-1),.multiple 23 1,.positive,.negative,.multiple 46 (-1),.negative,.multiple 14 (-1),
.negative,.negative,.negative,.negative,.multiple 59 1,.multiple 62 1,.multiple 48 1,.multiple 60 1,.multiple 82 1,.multiple 83 1,.multiple 95 (-1),.negative,
.multiple 91 (-1),.negative,.multiple 58 (-1),.multiple 58 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 65 (-1),.negative,
.positive,.positive,.multiple 88 (-1),.negative,.multiple 6 (-1),.multiple 6 1,.multiple 10 (-1),.multiple 3 1,.multiple 12 (-1),.multiple 0 1,.multiple 78 1,.multiple 85 1,
.multiple 94 (-1),.negative,.multiple 92 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 93 (-1),.negative,.multiple 87 (-1),.negative,
.multiple 66 (-1),.multiple 52 (-1),.positive,.positive,.multiple 68 (-1),.multiple 55 (-1),.multiple 11 (-1),.multiple 7 1,.multiple 86 (-1),.multiple 77 (-1),.positive,.positive,
.multiple 67 (-1),.multiple 45 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_18_3.linear,Pascal199Case_18_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 18) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_18_3.nonnegative x hx

#print axioms control

end Pascal199Wiring_18_3
