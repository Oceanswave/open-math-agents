import Pascal199Case_20_2

import Pascal199Observable

namespace Pascal199Wiring_20_2

open PascalForms Pascal199Observable

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-2],![0,1,-2,0],![0,1,-2,1],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-2],![0,1,1,-2],![0,2,-1,-1],![0,2,-1,0],![0,2,-1,2],![0,2,0,-1],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,-2],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,0,0],![1,-1,1,0],![1,-1,1,1],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,0,-2,0],![1,0,-1,-1],![1,0,-1,0],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,-1],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-4,-5,-2],![2,-3,-4,-2],![2,-3,-4,-1],![2,-3,1,-1],![2,-2,-3,-2],![2,-2,0,-3],![2,-2,1,-2],![2,-2,1,0],![2,-1,-3,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,1],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,0,-2],![2,-1,0,0],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,0],![2,-1,1,1],![2,-1,2,2],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,2],![2,0,0,-1],![2,0,1,-2],![2,1,-5,-3],![2,1,-4,-3],![2,1,-4,-2],![2,1,-3,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-1,-3],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-1],![2,2,-1,-1],![2,2,-1,0],![2,2,1,-2],![3,0,-2,-2],![3,0,-2,0],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,-2],![3,1,-2,0],![3,2,-1,-1],![3,2,-1,0],![4,-1,-3,-1],![4,-1,-3,0],![4,-1,0,-3],![4,-1,2,-1],![4,-1,2,0],![4,0,-2,-1],![4,0,-1,-2],![4,0,1,-2],![4,1,-2,-2],![4,1,-2,0],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,1],![4,1,-1,2],![4,1,2,-1],![4,2,-3,-3],![4,2,-3,-2],![4,2,-2,-1],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,-1],![4,2,-1,0],![4,2,0,-3],![4,2,0,-1],![4,2,1,-2],![4,3,-1,1],![4,4,2,-1],![5,2,-1,-1],![5,2,-1,0],![6,1,-2,0],![6,1,-2,1],![6,1,0,-2],![6,1,1,-2],![6,2,-1,0],![6,2,-1,2],![6,2,0,-1],![6,3,-2,-3],![6,3,-2,-2],![6,3,-1,-3],![6,3,-1,-1],![6,3,0,-2],![6,3,1,-2],![6,3,2,-1],![8,2,1,-2],![8,3,-1,1],![8,4,-1,-2],![8,4,0,-3],![8,4,0,-1],![8,4,1,-2],![10,4,2,-1],![10,5,0,-3],![10,5,0,-2],![10,5,1,-2],![12,6,1,-2],![12,6,2,-1]]

def wires : List Source := [
.positive,.negative,.multiple 18 (-1),.negative,.positive,.multiple 40 1,.positive,.multiple 38 1,.positive,.multiple 92 1,.multiple 130 (-1),.negative,
.multiple 101 (-1),.negative,.multiple 42 (-1),.multiple 42 (-1),.multiple 8 (-1),.multiple 0 (-1),.multiple 3 (-1),.multiple 3 (-1),.multiple 64 1,.positive,.multiple 36 (-1),.negative,
.positive,.positive,.multiple 57 (-1),.negative,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 79 1,
.multiple 111 (-1),.negative,.multiple 99 (-1),.negative,.multiple 31 1,.multiple 31 1,.multiple 65 1,.positive,.multiple 95 (-1),.negative,.multiple 53 (-1),.negative,
.multiple 23 (-1),.negative,.positive,.positive,.multiple 14 (-1),.negative,.positive,.negative,.multiple 52 (-1),.negative,.positive,.positive,
.multiple 12 (-1),.negative,.positive,.positive,.multiple 60 (-1),.negative,.positive,.negative,.positive,.multiple 40 1,.positive,.multiple 38 1,
.positive,.multiple 92 1,.multiple 123 (-1),.negative,.multiple 101 (-1),.negative,.multiple 20 1,.positive,.multiple 29 1,.positive,.multiple 64 1,.positive,
.multiple 97 (-1),.negative,.multiple 36 (-1),.negative,.multiple 57 (-1),.negative,.multiple 25 (-1),.negative,.multiple 16 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 34 1,.positive,.multiple 32 1,.positive,.multiple 79 1,.multiple 99 (-1),.negative,.multiple 65 1,.positive,
.positive,.positive,.positive,.positive,.multiple 14 (-1),.negative,.positive,.multiple 21 1,.multiple 52 (-1),.negative,.multiple 12 (-1),.negative,
.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 18 1,.multiple 58 1,.multiple 60 1,.negative,.multiple 131 (-1),
.negative,.multiple 98 (-1),.multiple 17 (-1),.multiple 17 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 37 (-1),
.positive,.positive,.negative,.multiple 93 (-1),.negative,.positive,.negative,.multiple 4 (-1),.negative,.multiple 9 (-1),.multiple 55 1,.multiple 63 1,
.negative,.multiple 112 (-1),.negative,.multiple 96 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 100 (-1),.negative,.multiple 81 (-1),
.negative,.multiple 35 (-1),.positive,.positive,.negative,.multiple 39 (-1),.negative,.multiple 1 (-1),.negative,.multiple 66 (-1),.positive,.positive,
.negative,.multiple 33 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 26 1,.multiple 27 1,.multiple 15 1,.multiple 18 1,
.multiple 58 1,.multiple 60 1,.negative,.multiple 114 (-1),.negative,.multiple 98 (-1),.positive,.positive,.positive,.positive,.positive,.positive,
.negative,.multiple 102 (-1),.negative,.multiple 37 (-1),.negative,.multiple 93 (-1),.negative,.multiple 41 (-1),.negative,.multiple 43 (-1),.negative,.multiple 4 (-1),
.negative,.multiple 9 (-1),.multiple 24 1,.multiple 28 1,.multiple 13 1,.multiple 19 1,.multiple 55 1,.multiple 63 1,.negative,.multiple 96 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.multiple 39 (-1),.multiple 22 1,.multiple 30 1,.negative,.multiple 66 (-1),.negative,.multiple 33 (-1),
.negative,.multiple 83 1,.negative,.multiple 118 1,.multiple 84 1,.multiple 123 1,.multiple 81 1,.multiple 140 1,.multiple 124 1,.multiple 142 1,.multiple 157 (-1),.negative,
.multiple 150 (-1),.negative,.multiple 120 (-1),.multiple 120 (-1),.multiple 77 (-1),.multiple 119 (-1),.multiple 80 (-1),.multiple 80 (-1),.positive,.multiple 75 (-1),.multiple 126 (-1),.negative,
.positive,.positive,.multiple 145 (-1),.multiple 78 1,.multiple 88 (-1),.multiple 88 1,.multiple 90 (-1),.multiple 122 1,.multiple 91 (-1),.multiple 139 1,.multiple 85 1,.multiple 148 1,
.multiple 156 (-1),.negative,.multiple 154 (-1),.negative,.multiple 76 (-1),.multiple 76 (-1),.positive,.multiple 74 (-1),.multiple 155 (-1),.negative,.multiple 151 (-1),.multiple 82 1,
.multiple 143 (-1),.multiple 87 1,.positive,.positive,.multiple 144 (-1),.multiple 121 1,.multiple 127 (-1),.multiple 141 1,.multiple 153 (-1),.multiple 86 1,.positive,.positive,
.multiple 149 (-1),.multiple 125 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 63 (-1),.negative,.multiple 107 (-1),.negative,
.multiple 51 (-1),.multiple 64 (-1),.multiple 129 (-1),.negative,.multiple 11 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.positive,.positive,.negative,.positive,.positive,.multiple 117 (-1),.negative,.positive,.negative,.multiple 62 (-1),.negative,
.multiple 106 (-1),.negative,.multiple 47 (-1),.negative,.multiple 94 (-1),.negative,.multiple 6 (-1),.negative,.positive,.positive,.positive,.positive,
.multiple 89 (-1),.negative,.multiple 73 (-1),.negative,.positive,.negative,.positive,.positive,.multiple 61 (-1),.negative,.multiple 50 (-1),.negative,
.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,.multiple 70 1,.negative,.multiple 104 1,.negative,
.multiple 114 1,.multiple 69 1,.multiple 132 1,.multiple 53 1,.multiple 136 1,.multiple 113 1,.multiple 129 (-1),.negative,.multiple 126 (-1),.negative,.multiple 108 (-1),.multiple 108 (-1),
.multiple 103 (-1),.multiple 48 (-1),.multiple 54 (-1),.multiple 54 (-1),.multiple 46 (-1),.positive,.positive,.negative,.positive,.positive,.multiple 56 1,.negative,
.positive,.negative,.multiple 115 1,.negative,.multiple 133 1,.negative,.multiple 147 1,.multiple 68 1,.multiple 94 (-1),.negative,.multiple 87 (-1),.negative,
.multiple 45 (-1),.multiple 45 (-1),.multiple 44 (-1),.positive,.multiple 7 (-1),.negative,.multiple 71 1,.negative,.positive,.negative,.positive,.positive,
.multiple 116 1,.negative,.multiple 137 1,.negative,.positive,.negative,.positive,.positive,.positive,.negative,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 84 1,.multiple 69 1,.multiple 81 1,.multiple 53 1,.multiple 124 1,.multiple 113 1,.multiple 152 (-1),.negative,
.multiple 138 (-1),.negative,.multiple 67 (-1),.multiple 67 (-1),.positive,.positive,.positive,.positive,.positive,.positive,.multiple 72 (-1),.negative,
.positive,.positive,.multiple 117 (-1),.negative,.positive,.negative,.multiple 5 1,.negative,.multiple 2 1,.negative,.multiple 128 1,.multiple 109 1,
.multiple 146 (-1),.negative,.multiple 134 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 135 (-1),.negative,.multiple 110 (-1),.negative,
.multiple 59 (-1),.negative,.positive,.positive,.multiple 61 (-1),.negative,.multiple 10 1,.negative,.multiple 105 (-1),.negative,.positive,.positive,
.multiple 49 (-1),.negative,.positive,.positive]

def target : Form := ⟨Pascal199Case_20_2.linear,Pascal199Case_20_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 20) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact Pascal199Case_20_2.nonnegative x hx

#print axioms control

end Pascal199Wiring_20_2
