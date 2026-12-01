import PascalFifth_19_3

import PascalOneFifth

namespace PascalWiring_19_3

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,0],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,0],![0,2,0,-3],![0,2,0,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,2],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,0,-3],![1,0,0,-2],![1,1,-2,0],![1,1,1,-2],![1,2,-1,0],![1,2,2,-1],![2,-2,1,2],![2,-2,1,3],![2,-1,-3,0],![2,-1,-2,0],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,0],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,0,-3,0],![2,0,0,-3],![2,0,1,-1],![2,1,-2,0],![2,1,1,-2],![2,1,1,-1],![2,2,2,-1],![2,3,1,-3],![2,3,1,-2],![2,4,1,-3],![2,4,1,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-1],![3,2,-1,0],![3,2,2,-1],![4,-1,2,3],![4,1,-2,0],![4,1,-1,0],![4,1,1,-2],![4,1,1,-1],![4,2,-1,0],![4,2,2,-1],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![5,2,-1,0],![5,2,2,-1],![6,5,3,-2],![6,5,3,-1],![8,6,4,-1],![8,7,4,-2],![10,8,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 25 1,.multiple 24 1,.multiple 43 1,.multiple 42 1,.multiple 82 (-1),.negative,.multiple 75 (-1),.negative,
.multiple 16 (-1),.multiple 16 (-1),.positive,.positive,.multiple 68 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.negative,.multiple 6 (-1),.negative,.multiple 10 (-1),.negative,.multiple 44 1,.multiple 41 1,.multiple 74 (-1),.negative,.multiple 64 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 55 (-1),.negative,.multiple 31 (-1),.negative,.positive,.positive,.multiple 33 (-1),.negative,
.multiple 5 (-1),.negative,.multiple 26 1,.multiple 23 1,.multiple 52 (-1),.negative,.positive,.positive,.multiple 30 (-1),.negative,.positive,.positive,
.negative,.negative,.multiple 25 1,.multiple 24 1,.multiple 17 1,.multiple 15 1,.multiple 43 1,.multiple 42 1,.multiple 75 (-1),.negative,.multiple 65 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 70 (-1),.negative,.multiple 57 (-1),.negative,.multiple 35 (-1),.negative,.multiple 6 (-1),.negative,
.multiple 10 (-1),.negative,.multiple 18 1,.multiple 14 1,.multiple 44 1,.multiple 41 1,.multiple 74 (-1),.negative,.multiple 64 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 33 (-1),.negative,.multiple 5 (-1),.negative,.multiple 26 1,.multiple 23 1,.multiple 45 1,.multiple 40 1,
.multiple 52 (-1),.negative,.positive,.positive,.multiple 32 (-1),.multiple 17 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 54 1,.multiple 39 1,
.multiple 69 1,.multiple 63 1,.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 22 1,.multiple 22 1,.multiple 51 1,.multiple 38 1,.negative,.multiple 47 (-1),.negative,.multiple 27 (-1),.multiple 67 1,.multiple 67 1,
.negative,.multiple 20 (-1),.multiple 7 (-1),.positive,.multiple 28 1,.positive,.negative,.multiple 50 (-1),.multiple 72 1,.multiple 72 1,.negative,.multiple 21 (-1),
.multiple 81 1,.multiple 81 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 29 1,.multiple 13 1,.multiple 54 1,.multiple 39 1,.negative,.negative,.negative,.multiple 46 (-1),.multiple 34 (-1),.multiple 19 (-1),
.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 51 1,.multiple 38 1,.multiple 66 1,.multiple 62 1,.multiple 76 1,.multiple 73 1,.negative,.multiple 20 (-1),.multiple 7 (-1),.positive,.multiple 28 1,.positive,
.positive,.positive,.negative,.multiple 50 (-1),.negative,.negative,.negative,.negative,.positive,.multiple 56 1,.positive,.multiple 77 1,
.multiple 87 (-1),.negative,.multiple 85 (-1),.negative,.multiple 53 (-1),.multiple 53 (-1),.positive,.positive,.multiple 84 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 4 (-1),.multiple 4 1,.multiple 9 (-1),.multiple 3 1,.multiple 12 (-1),.multiple 2 1,.positive,.multiple 78 1,
.multiple 86 (-1),.negative,.multiple 83 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 80 (-1),.negative,.multiple 59 (-1),.multiple 48 (-1),
.positive,.positive,.multiple 61 (-1),.multiple 49 (-1),.multiple 11 (-1),.multiple 8 1,.multiple 36 1,.multiple 58 1,.multiple 79 (-1),.multiple 71 (-1),.positive,.positive,
.multiple 60 (-1),.multiple 37 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_19_3.linear,PascalFifth_19_3.fs⟩

theorem correct : compresses (raw (PascalData.ranks 19) 3) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_19_3.nonnegative x hx

#print axioms control

end PascalWiring_19_3
