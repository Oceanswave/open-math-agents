import PascalFifth_20_3

import PascalOneFifth

namespace PascalWiring_20_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-2],![0,1,-2,0],![0,1,-2,1],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,2,-1,-1],![0,2,-1,0],![0,2,-1,2],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,-2],![1,-1,-1,0],![1,-1,0,0],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,0],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,-1],![1,2,-1,-1],![1,2,-1,0],![2,-2,-1,-3],![2,-2,0,-3],![2,-1,-3,-3],![2,-1,-3,0],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,0,-2],![2,-1,0,0],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,1],![2,-1,2,0],![2,-1,2,2],![2,0,-3,-3],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,-1],![2,1,-2,-2],![2,1,-2,0],![2,1,-1,0],![2,2,-1,-1],![2,2,-1,0],![2,3,-1,2],![3,0,-2,0],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,-2],![3,1,-1,-1],![3,1,-1,0],![3,2,-1,-1],![3,2,-1,0],![4,-1,0,-3],![4,0,-1,-2],![4,0,1,-2],![4,1,-2,-2],![4,1,-2,0],![4,1,-1,-1],![4,1,-1,0],![4,2,-1,-1],![4,2,-1,0],![4,3,-1,1],![5,2,-1,-1],![5,2,-1,0],![6,1,0,-2],![6,2,1,-1],![8,2,1,-2],![8,3,1,-1],![10,4,2,-1]]

def wires : List Source := [
.positive,.negative,.multiple 15 (-1),.negative,.positive,.multiple 30 1,.positive,.multiple 55 1,.multiple 76 (-1),.negative,.multiple 73 (-1),.negative,
.multiple 31 (-1),.multiple 31 (-1),.multiple 6 (-1),.multiple 0 (-1),.multiple 62 (-1),.negative,.multiple 3 (-1),.multiple 3 (-1),.multiple 45 1,.positive,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 52 1,.multiple 69 (-1),.negative,.multiple 61 (-1),.negative,
.multiple 24 1,.multiple 24 1,.multiple 47 1,.positive,.multiple 37 (-1),.negative,.multiple 20 (-1),.negative,.positive,.positive,.multiple 11 (-1),.negative,
.positive,.negative,.positive,.multiple 18 1,.multiple 35 (-1),.negative,.positive,.positive,.multiple 9 (-1),.negative,.positive,.positive,
.positive,.negative,.positive,.multiple 30 1,.positive,.multiple 28 1,.positive,.multiple 55 1,.multiple 73 (-1),.negative,.multiple 64 (-1),.negative,
.multiple 17 1,.positive,.multiple 45 1,.positive,.multiple 59 (-1),.negative,.multiple 39 (-1),.negative,.multiple 13 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 25 1,.positive,.multiple 52 1,.multiple 69 (-1),.negative,.multiple 61 (-1),.negative,.multiple 47 1,.positive,
.positive,.positive,.positive,.positive,.multiple 11 (-1),.negative,.positive,.negative,.positive,.multiple 18 1,.positive,.multiple 48 1,
.multiple 35 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 21 1,.multiple 22 1,.multiple 40 1,.multiple 42 1,.negative,.multiple 77 (-1),
.negative,.multiple 72 (-1),.multiple 14 (-1),.multiple 14 (-1),.positive,.positive,.negative,.multiple 63 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 7 (-1),.multiple 38 1,.multiple 44 1,.negative,.multiple 70 (-1),
.negative,.multiple 58 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 53 (-1),.negative,.multiple 27 (-1),.positive,.positive,
.negative,.multiple 29 (-1),.negative,.multiple 1 (-1),.multiple 19 1,.multiple 23 1,.negative,.multiple 49 (-1),.positive,.positive,.negative,.multiple 26 (-1),
.positive,.positive,.negative,.negative,.multiple 21 1,.multiple 22 1,.multiple 12 1,.multiple 15 1,.multiple 40 1,.multiple 42 1,.negative,.multiple 72 (-1),
.negative,.multiple 60 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 65 (-1),.negative,.multiple 56 (-1),.negative,.multiple 32 (-1),
.negative,.multiple 4 (-1),.negative,.multiple 7 (-1),.multiple 10 1,.multiple 16 1,.multiple 38 1,.multiple 44 1,.negative,.multiple 70 (-1),.negative,.multiple 58 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 29 (-1),.negative,.multiple 1 (-1),.multiple 19 1,.multiple 23 1,
.multiple 36 1,.multiple 46 1,.negative,.multiple 49 (-1),.negative,.negative,.negative,.negative,.multiple 54 1,.multiple 51 1,.multiple 74 1,.multiple 71 1,
.multiple 82 (-1),.negative,.multiple 81 (-1),.negative,.multiple 50 (-1),.multiple 50 (-1),.positive,.positive,.multiple 79 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.positive,.negative,.multiple 5 1,.negative,.multiple 2 1,.negative,.multiple 75 1,.multiple 67 1,
.multiple 80 (-1),.negative,.multiple 78 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 68 (-1),.negative,.multiple 41 (-1),.negative,
.positive,.positive,.multiple 43 (-1),.negative,.multiple 8 1,.negative,.multiple 57 1,.multiple 33 1,.multiple 66 (-1),.negative,.positive,.positive,
.multiple 34 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_20_3.linear,PascalFifth_20_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 20) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_20_3.nonnegative x hx

#print axioms control

end PascalWiring_20_3
