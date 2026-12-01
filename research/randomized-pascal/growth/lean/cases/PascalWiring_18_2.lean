import PascalFifth_18_2

import PascalOneFifth

namespace PascalWiring_18_2

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,0],![0,2,0,-3],![0,2,1,-1],![0,3,0,-2],![0,3,1,-2],![0,3,2,-1],![0,4,0,-3],![0,5,0,-3],![0,5,0,-2],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,0,0],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-4,-5,-3],![2,-3,-4,-3],![2,-3,-4,-2],![2,-3,1,2],![2,-3,1,3],![2,-2,-3,-1],![2,-2,-1,2],![2,-2,0,3],![2,-2,1,1],![2,-2,1,3],![2,-1,-3,-3],![2,-1,-3,0],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,0,0],![2,-1,0,2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,-1,2,2],![2,0,-3,-3],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,-3],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,1,-1],![2,1,-5,-2],![2,1,-4,-2],![2,1,-4,-1],![2,1,-3,-2],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,2],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-1],![2,2,-1,0],![2,2,1,-2],![2,2,1,-1],![2,3,-1,-3],![2,3,0,-2],![2,3,1,-2],![2,3,2,-1],![2,4,0,-3],![2,4,1,-2],![2,5,1,-2],![2,5,1,-1],![2,6,1,-1],![2,7,1,-2],![3,0,-2,-2],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,0],![3,1,-1,-1],![3,1,-1,0],![3,2,-1,-1],![3,2,-1,0],![4,-1,-3,-3],![4,-1,-3,-2],![4,-1,0,3],![4,-1,2,3],![4,0,-2,-1],![4,0,-1,1],![4,1,-2,-2],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,0],![4,2,-3,-1],![4,2,-3,0],![4,2,-2,-1],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,1],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,-1,-2],![4,3,1,-2],![4,3,2,-1],![4,5,0,-3],![4,5,1,-2],![4,8,2,-1],![5,2,-1,-1],![5,2,-1,0],![6,1,-2,-3],![6,2,-1,-3],![6,2,-1,-1],![6,3,-2,1],![6,3,-1,0],![6,3,-1,2],![6,3,0,-2],![6,4,1,-2],![6,5,0,-2],![6,5,1,-1],![8,3,-1,-3],![8,3,-1,-2],![8,4,-1,1],![8,4,-1,2],![8,4,0,-3],![8,5,1,-2],![8,5,1,-1],![8,6,1,-1],![8,7,1,-2],![10,5,0,-3],![10,5,0,-2],![10,6,1,-1],![10,8,2,-1],![12,7,1,-2],![12,8,2,-1]]

def wires : List Source := [
.negative,.negative,.negative,.negative,.multiple 33 1,.multiple 32 1,.multiple 61 1,.multiple 59 1,.multiple 143 (-1),.negative,.multiple 125 (-1),.negative,
.multiple 24 (-1),.multiple 24 (-1),.positive,.positive,.multiple 111 (-1),.negative,.positive,.positive,.positive,.positive,.positive,.positive,
.positive,.negative,.multiple 4 (-1),.negative,.multiple 10 (-1),.negative,.multiple 64 1,.multiple 56 1,.multiple 121 (-1),.negative,.multiple 107 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 81 (-1),.negative,.multiple 38 (-1),.negative,.positive,.positive,.multiple 39 (-1),.negative,
.multiple 1 (-1),.negative,.multiple 35 1,.multiple 29 1,.multiple 69 (-1),.negative,.positive,.positive,.multiple 36 (-1),.negative,.positive,.positive,
.negative,.negative,.multiple 33 1,.multiple 32 1,.multiple 26 1,.multiple 22 1,.multiple 61 1,.multiple 59 1,.multiple 125 (-1),.negative,.multiple 108 (-1),.negative,
.positive,.positive,.positive,.positive,.multiple 113 (-1),.negative,.multiple 93 (-1),.negative,.multiple 42 (-1),.negative,.multiple 4 (-1),.negative,
.multiple 10 (-1),.negative,.multiple 28 1,.multiple 20 1,.multiple 64 1,.multiple 56 1,.multiple 121 (-1),.negative,.multiple 107 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 39 (-1),.negative,.multiple 1 (-1),.negative,.multiple 35 1,.multiple 29 1,.multiple 68 1,.multiple 54 1,
.multiple 69 (-1),.negative,.negative,.positive,.negative,.multiple 26 (-1),.multiple 41 1,.positive,.multiple 94 1,.positive,.negative,.multiple 144 (-1),
.negative,.multiple 131 (-1),.multiple 43 (-1),.multiple 43 (-1),.multiple 2 (-1),.multiple 11 (-1),.negative,.multiple 112 (-1),.multiple 5 (-1),.multiple 5 (-1),.positive,.multiple 63 1,
.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 83 1,.positive,.negative,.multiple 122 (-1),
.negative,.multiple 110 (-1),.multiple 34 1,.multiple 34 1,.positive,.multiple 67 1,.negative,.multiple 58 (-1),.negative,.multiple 31 (-1),.positive,.positive,
.negative,.multiple 23 (-1),.negative,.positive,.multiple 30 1,.positive,.negative,.multiple 55 (-1),.positive,.positive,.negative,.multiple 21 (-1),
.positive,.positive,.negative,.positive,.multiple 41 1,.positive,.multiple 40 1,.positive,.multiple 94 1,.positive,.negative,.multiple 131 (-1),
.negative,.multiple 114 (-1),.positive,.multiple 27 1,.positive,.multiple 63 1,.negative,.multiple 109 (-1),.negative,.multiple 60 (-1),.negative,.multiple 25 (-1),
.negative,.positive,.negative,.positive,.multiple 37 1,.positive,.multiple 83 1,.positive,.negative,.multiple 122 (-1),.negative,.multiple 110 (-1),
.positive,.multiple 67 1,.positive,.positive,.positive,.positive,.negative,.multiple 23 (-1),.negative,.positive,.multiple 30 1,.positive,
.multiple 70 1,.positive,.negative,.multiple 55 (-1),.negative,.multiple 73 1,.negative,.multiple 115 1,.multiple 74 1,.multiple 125 1,.multiple 126 1,.multiple 147 1,
.multiple 169 (-1),.negative,.multiple 166 (-1),.negative,.multiple 119 (-1),.multiple 119 (-1),.multiple 49 (-1),.multiple 116 (-1),.multiple 161 (-1),.negative,.multiple 57 (-1),.multiple 57 (-1),
.positive,.multiple 45 (-1),.positive,.positive,.multiple 90 (-1),.multiple 90 1,.multiple 96 (-1),.multiple 124 1,.multiple 100 (-1),.multiple 145 1,.multiple 75 1,.multiple 156 1,
.multiple 168 (-1),.negative,.multiple 165 (-1),.negative,.multiple 46 (-1),.multiple 46 (-1),.positive,.multiple 44 (-1),.multiple 160 (-1),.multiple 72 1,.multiple 151 (-1),.multiple 89 1,
.positive,.positive,.multiple 152 (-1),.multiple 123 1,.multiple 138 (-1),.multiple 146 1,.multiple 95 (-1),.multiple 155 1,.multiple 164 (-1),.multiple 88 1,.positive,.positive,
.multiple 159 (-1),.multiple 134 1,.positive,.positive,.negative,.negative,.negative,.negative,.negative,.multiple 64 (-1),.multiple 63 (-1),.multiple 52 (-1),
.multiple 142 (-1),.negative,.multiple 105 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 104 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 8 (-1),.multiple 8 1,.multiple 96 (-1),.multiple 65 (-1),.multiple 139 (-1),.multiple 118 (-1),.multiple 76 (-1),.multiple 47 (-1),
.multiple 106 (-1),.negative,.multiple 19 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 103 (-1),.negative,.multiple 14 (-1),.multiple 7 1,
.positive,.positive,.multiple 102 (-1),.multiple 66 (-1),.multiple 99 (-1),.multiple 53 (-1),.multiple 95 (-1),.multiple 48 (-1),.multiple 18 (-1),.multiple 6 1,.positive,.positive,
.multiple 17 (-1),.multiple 12 1,.positive,.positive,.multiple 86 1,.negative,.multiple 128 1,.negative,.multiple 131 1,.multiple 85 1,.multiple 149 1,.multiple 130 1,
.multiple 136 (-1),.negative,.multiple 135 (-1),.negative,.multiple 129 (-1),.multiple 129 (-1),.multiple 127 (-1),.multiple 80 (-1),.multiple 92 (-1),.negative,.multiple 82 (-1),.multiple 82 (-1),
.multiple 79 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 132 1,.negative,.multiple 148 1,.negative,.multiple 157 1,.multiple 84 1,
.multiple 91 (-1),.negative,.multiple 89 (-1),.negative,.multiple 78 (-1),.multiple 78 (-1),.multiple 77 (-1),.positive,.multiple 87 1,.negative,.positive,.negative,
.positive,.positive,.multiple 133 1,.negative,.multiple 150 1,.negative,.multiple 158 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 74 1,.multiple 85 1,.multiple 126 1,.multiple 130 1,
.multiple 167 (-1),.negative,.multiple 162 (-1),.negative,.multiple 71 (-1),.multiple 71 (-1),.positive,.positive,.multiple 154 (-1),.negative,.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 8 (-1),.multiple 8 1,.multiple 13 (-1),.multiple 3 1,.multiple 16 (-1),.multiple 0 1,.multiple 120 1,.multiple 137 1,
.multiple 163 (-1),.negative,.multiple 153 (-1),.negative,.positive,.positive,.positive,.positive,.multiple 141 (-1),.negative,.multiple 98 (-1),.multiple 62 (-1),
.positive,.positive,.multiple 102 (-1),.multiple 66 (-1),.multiple 15 (-1),.multiple 9 1,.multiple 50 1,.multiple 97 1,.multiple 140 (-1),.multiple 117 (-1),.positive,.positive,
.multiple 101 (-1),.multiple 51 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_18_2.linear,PascalFifth_18_2.fs⟩

theorem correct : compresses (raw (PascalData.ranks 18) 2) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_18_2.nonnegative x hx

#print axioms control

end PascalWiring_18_2
