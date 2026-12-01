import Pascal199Case_8_3

import Pascal199Observable

namespace Pascal199Wiring_8_3

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,0],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,0],![0,2,0,-3],![0,2,0,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,-2,0],![1,0,0,-3],![1,0,0,-2],![1,0,0,-1],![1,1,-2,0],![1,1,1,-2],![1,1,1,-1],![1,2,-1,0],![1,2,2,-1],![2,-2,1,3],![2,-1,-3,0],![2,-1,-2,0],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,0],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,0,-3,0],![2,0,0,-3],![2,0,1,-1],![2,1,-2,0],![2,1,1,-2],![2,1,1,-1],![2,2,-1,0],![2,2,1,-1],![2,2,2,-1],![2,3,1,-2],![2,4,1,-3],![2,4,1,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-2],![3,2,-1,0],![3,2,2,-1],![4,-1,2,3],![4,1,-2,0],![4,1,-1,0],![4,1,1,-2],![4,1,1,-1],![4,2,-1,0],![4,2,2,-1],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,5,2,-1],![5,2,-1,0],![5,2,2,-1],![6,4,3,-1],![6,5,3,-2],![6,6,3,-2],![8,7,4,-2],![10,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 17 (-1),.multiple 38 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 45 1,.multiple 58 1,.negative,.negative,
.multiple 68 1,.multiple 74 1,.multiple 50 (-1),.negative,.positive,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 22 1,.multiple 22 1,.multiple 44 1,.multiple 55 1,.negative,.negative,.multiple 51 (-1),.negative,
.multiple 31 (-1),.negative,.multiple 72 1,.multiple 72 1,.multiple 20 (-1),.negative,.positive,.multiple 7 (-1),.multiple 54 (-1),.negative,.multiple 77 1,.multiple 77 1,
.multiple 21 (-1),.negative,.multiple 87 1,.multiple 87 1,.multiple 48 (-1),.multiple 61 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.negative,.negative,.negative,.multiple 13 1,.multiple 33 1,.multiple 23 1,.multiple 34 1,.multiple 45 1,.multiple 58 1,
.negative,.negative,.negative,.negative,.multiple 50 (-1),.negative,.multiple 30 (-1),.negative,.multiple 19 (-1),.multiple 41 (-1),.positive,.multiple 1 (-1),
.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.multiple 44 1,.multiple 55 1,
.multiple 67 1,.multiple 71 1,.multiple 78 1,.multiple 81 1,.multiple 20 (-1),.negative,.positive,.multiple 32 1,.multiple 54 (-1),.negative,.multiple 21 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 17 1,.multiple 47 1,.multiple 48 1,.negative,.multiple 88 (-1),
.negative,.multiple 70 (-1),.multiple 16 (-1),.multiple 16 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 37 (-1),
.positive,.positive,.negative,.multiple 63 (-1),.negative,.positive,.negative,.multiple 6 (-1),.negative,.multiple 10 (-1),.multiple 46 1,.multiple 49 1,
.negative,.multiple 79 (-1),.negative,.multiple 69 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 73 (-1),.negative,.multiple 59 (-1),
.negative,.multiple 36 (-1),.positive,.positive,.negative,.multiple 39 (-1),.negative,.multiple 5 (-1),.negative,.multiple 56 (-1),.positive,.positive,
.negative,.multiple 35 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 17 1,
.multiple 47 1,.multiple 48 1,.negative,.multiple 80 (-1),.negative,.multiple 70 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 75 (-1),.negative,.multiple 37 (-1),.negative,.multiple 63 (-1),.negative,.multiple 40 (-1),.negative,.multiple 42 (-1),.negative,.multiple 6 (-1),
.negative,.multiple 10 (-1),.multiple 25 1,.multiple 28 1,.multiple 14 1,.multiple 18 1,.multiple 46 1,.multiple 49 1,.negative,.multiple 69 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 39 (-1),.multiple 24 1,.multiple 29 1,.negative,.multiple 56 (-1),.negative,.multiple 35 (-1),
.negative,.negative,.negative,.negative,.multiple 60 1,.positive,.multiple 59 1,.multiple 51 1,.multiple 82 1,.positive,.negative,.multiple 93 (-1),
.negative,.multiple 89 (-1),.multiple 57 (-1),.multiple 57 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 62 (-1),
.positive,.positive,.negative,.multiple 86 (-1),.multiple 4 1,.multiple 4 (-1),.multiple 3 1,.multiple 9 (-1),.multiple 2 1,.multiple 12 (-1),.multiple 83 1,.positive,
.negative,.multiple 92 (-1),.negative,.multiple 90 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 91 (-1),.negative,.multiple 85 (-1),
.multiple 52 (-1),.multiple 64 (-1),.positive,.positive,.multiple 53 (-1),.multiple 66 (-1),.multiple 8 1,.multiple 11 (-1),.multiple 76 (-1),.multiple 84 (-1),.positive,.positive,
.multiple 43 (-1),.multiple 65 (-1),.positive,.positive]

def target : Form := ⟨Pascal199Case_8_3.linear,Pascal199Case_8_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 8) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_8_3.nonnegative x hx

#print axioms control

end Pascal199Wiring_8_3
