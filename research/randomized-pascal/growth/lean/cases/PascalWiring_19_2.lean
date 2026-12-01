import PascalFifth_19_2

import PascalOneFifth

namespace PascalWiring_19_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,0],![0,2,0,-3],![0,2,0,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,4,1,-3],![0,5,2,-3],![0,5,3,-2],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,2],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,0,-3],![1,0,0,-2],![1,1,-2,0],![1,1,1,-2],![1,2,-1,0],![1,2,2,-1],![2,-4,-2,-3],![2,-3,-2,-3],![2,-3,-2,2],![2,-3,-1,-2],![2,-3,-1,3],![2,-2,-2,1],![2,-2,0,-1],![2,-2,0,3],![2,-2,1,2],![2,-2,1,3],![2,-1,-3,0],![2,-1,-2,0],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,2],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,0],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,2],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,2],![2,1,-1,3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,3,-2],![2,1,3,-1],![2,1,4,-2],![2,2,-1,-2],![2,2,0,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-3],![2,3,1,-2],![2,4,1,-3],![2,4,1,-2],![2,5,2,-2],![2,5,3,-1],![2,6,4,-1],![2,7,4,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-1],![3,2,-1,0],![3,2,2,-1],![4,-1,-1,-3],![4,-1,0,-2],![4,-1,0,3],![4,-1,2,3],![4,0,-1,1],![4,0,1,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,0],![4,1,0,-2],![4,1,1,-2],![4,1,1,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,-1,3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,4,-1],![4,2,5,-1],![4,3,0,-2],![4,3,0,-1],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,8,5,-1],![5,2,-1,0],![5,2,2,-1],![6,1,0,-3],![6,2,0,-3],![6,2,2,-1],![6,3,1,-2],![6,4,1,-2],![6,5,3,-2],![6,5,3,-1],![8,3,1,-3],![8,3,2,-2],![8,4,1,-3],![8,5,2,-2],![8,5,3,-1],![8,6,4,-1],![8,7,4,-2],![10,5,2,-3],![10,5,3,-2],![10,6,4,-1],![10,8,5,-1],![12,7,4,-2],![12,8,5,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 32 1,.multiple 31 1,.multiple 58 1,.multiple 57 1,.multiple 142 (-1),.negative,.multiple 125 (-1),.negative,
.multiple 23 (-1),.multiple 23 (-1),.positive,.positive,.multiple 111 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.negative,.multiple 8 (-1),.negative,.multiple 13 (-1),.negative,.multiple 59 1,.multiple 56 1,.multiple 124 (-1),.negative,.multiple 107 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 86 (-1),.negative,.multiple 38 (-1),.negative,.positive,.positive,.multiple 40 (-1),.negative,
.multiple 7 (-1),.negative,.multiple 33 1,.multiple 30 1,.multiple 72 (-1),.negative,.positive,.positive,.multiple 37 (-1),.negative,.positive,.positive,
.negative,.negative,.multiple 32 1,.multiple 31 1,.multiple 24 1,.multiple 22 1,.multiple 58 1,.multiple 57 1,.multiple 125 (-1),.negative,.multiple 108 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 113 (-1),.negative,.multiple 94 (-1),.negative,.multiple 42 (-1),.negative,.multiple 8 (-1),.negative,
.multiple 13 (-1),.negative,.multiple 25 1,.multiple 21 1,.multiple 59 1,.multiple 56 1,.multiple 124 (-1),.negative,.multiple 107 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 40 (-1),.negative,.multiple 7 (-1),.negative,.multiple 33 1,.multiple 30 1,.multiple 60 1,.multiple 55 1,
.multiple 72 (-1),.negative,.positive,.positive,.multiple 39 (-1),.multiple 24 (-1),.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 78 1,.multiple 54 1,
.multiple 112 1,.multiple 106 1,.negative,.positive,.multiple 3 (-1),.positive,.multiple 1 (-1),.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 29 1,.multiple 29 1,.multiple 68 1,.multiple 53 1,.negative,.multiple 64 (-1),.negative,.multiple 34 (-1),.multiple 110 1,.multiple 110 1,
.negative,.multiple 27 (-1),.multiple 10 (-1),.positive,.multiple 35 1,.positive,.negative,.multiple 67 (-1),.multiple 120 1,.multiple 120 1,.negative,.multiple 28 (-1),
.multiple 141 1,.multiple 141 1,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,
.negative,.negative,.multiple 36 1,.multiple 20 1,.multiple 78 1,.multiple 54 1,.negative,.negative,.negative,.multiple 62 (-1),.multiple 41 (-1),.multiple 26 (-1),
.multiple 3 (-1),.positive,.multiple 1 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 68 1,.multiple 53 1,.multiple 109 1,.multiple 105 1,.multiple 127 1,.multiple 122 1,.negative,.multiple 27 (-1),.multiple 10 (-1),.positive,.multiple 35 1,.positive,
.positive,.positive,.negative,.multiple 67 (-1),.negative,.multiple 73 1,.negative,.multiple 114 1,.positive,.multiple 125 1,.positive,.multiple 145 1,
.multiple 162 (-1),.negative,.multiple 159 (-1),.negative,.multiple 119 (-1),.multiple 119 (-1),.multiple 49 (-1),.multiple 115 (-1),.multiple 154 (-1),.negative,.multiple 61 (-1),.multiple 61 (-1),
.positive,.multiple 44 (-1),.positive,.positive,.multiple 85 (-1),.multiple 85 1,.multiple 93 (-1),.multiple 123 1,.multiple 96 (-1),.multiple 143 1,.positive,.multiple 151 1,
.multiple 161 (-1),.negative,.multiple 158 (-1),.negative,.multiple 46 (-1),.multiple 46 (-1),.positive,.multiple 43 (-1),.multiple 153 (-1),.multiple 69 1,.multiple 146 (-1),.multiple 81 1,
.positive,.positive,.multiple 147 (-1),.multiple 121 1,.multiple 135 (-1),.multiple 144 1,.multiple 92 (-1),.multiple 150 1,.multiple 157 (-1),.multiple 75 1,.positive,.positive,
.multiple 152 (-1),.multiple 126 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 71 (-1),.multiple 59 (-1),.multiple 54 (-1),.multiple 48 (-1),
.multiple 140 (-1),.negative,.multiple 103 (-1),.negative,.multiple 118 1,.multiple 118 1,.positive,.positive,.multiple 102 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 6 (-1),.multiple 6 1,.multiple 93 (-1),.multiple 63 (-1),.multiple 136 (-1),.multiple 116 (-1),.multiple 70 (-1),.multiple 45 (-1),
.multiple 104 (-1),.negative,.multiple 19 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 101 (-1),.negative,.multiple 16 (-1),.multiple 2 1,
.positive,.positive,.multiple 100 (-1),.multiple 66 (-1),.multiple 95 (-1),.multiple 50 (-1),.multiple 92 (-1),.multiple 47 (-1),.multiple 18 (-1),.multiple 0 1,.positive,.positive,
.multiple 17 (-1),.multiple 9 1,.positive,.positive,.positive,.negative,.multiple 127 1,.negative,.positive,.multiple 87 1,.positive,.multiple 132 1,
.multiple 134 (-1),.negative,.multiple 133 (-1),.negative,.multiple 131 (-1),.multiple 131 (-1),.multiple 130 (-1),.multiple 84 (-1),.multiple 90 (-1),.negative,.multiple 85 (-1),.multiple 85 (-1),
.multiple 77 (-1),.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 88 1,
.multiple 91 (-1),.negative,.multiple 89 (-1),.negative,.multiple 81 (-1),.multiple 81 (-1),.multiple 76 (-1),.positive,.multiple 79 1,.negative,.multiple 82 1,.negative,
.positive,.positive,.multiple 128 1,.negative,.positive,.negative,.positive,.multiple 83 (-1),.multiple 80 1,.negative,.positive,.positive,
.multiple 129 1,.negative,.positive,.positive,.negative,.negative,.negative,.negative,.positive,.multiple 87 1,.positive,.multiple 132 1,
.multiple 160 (-1),.negative,.multiple 155 (-1),.negative,.multiple 74 (-1),.multiple 74 (-1),.positive,.positive,.multiple 149 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 6 (-1),.multiple 6 1,.multiple 12 (-1),.multiple 5 1,.multiple 15 (-1),.multiple 4 1,.positive,.multiple 137 1,
.multiple 156 (-1),.negative,.multiple 148 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 139 (-1),.negative,.multiple 98 (-1),.multiple 65 (-1),
.positive,.positive,.multiple 100 (-1),.multiple 66 (-1),.multiple 14 (-1),.multiple 11 1,.multiple 51 1,.multiple 97 1,.multiple 138 (-1),.multiple 117 (-1),.positive,.positive,
.multiple 99 (-1),.multiple 52 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_19_2.linear,PascalFifth_19_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 19) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_19_2.nonnegative x hx

#print axioms control

end PascalWiring_19_2
