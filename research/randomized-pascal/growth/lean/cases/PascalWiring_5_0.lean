import PascalFifth_5_0

import PascalOneFifth

namespace PascalWiring_5_0

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-3],![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,0,3,-2],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,0],![0,1,-2,3],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,2],![0,1,-1,4],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-2],![0,1,2,-1],![0,1,3,-2],![0,1,4,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,1],![0,2,-1,2],![0,2,-1,3],![0,2,-1,4],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,2,3,-1],![0,2,4,-1],![0,2,5,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,3,2,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,1],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-2],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,-2],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,-6],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,1],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,1,4],![2,-1,1,6],![2,-1,2,-2],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-5],![2,0,-1,-4],![2,0,-1,-1],![2,0,-1,1],![2,0,0,-3],![2,0,1,-1],![2,0,2,-1],![2,0,3,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,0],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,2],![2,1,-1,4],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,2,-1],![2,1,3,-2],![2,1,4,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-4],![2,3,1,-2],![2,3,2,-2],![2,3,2,-1],![2,4,1,-4],![2,4,1,-3],![2,4,1,-2],![2,4,1,-1],![2,4,2,-1],![2,4,3,-1],![2,5,2,-2],![2,5,3,-1],![3,0,0,-2],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,-1],![4,1,-2,2],![4,1,-1,-6],![4,1,-1,-4],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,2,-1],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,1],![4,2,-1,2],![4,2,-1,3],![4,2,-1,4],![4,2,0,-5],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,3,-1],![4,2,4,-1],![4,2,5,-1],![4,3,0,-1],![4,3,1,-4],![4,3,1,-2],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,2,-1],![4,5,2,-3],![4,5,3,-2],![4,6,3,-1],![4,6,4,-1],![4,7,4,-1],![5,2,2,-1],![5,5,2,-1],![6,3,0,-5],![6,3,0,-4],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,3,2,-1],![6,4,1,-4],![6,4,1,-3],![6,4,1,-2],![6,4,1,-1],![6,4,2,-1],![6,4,3,-1],![6,5,2,-3],![6,5,3,-2],![6,6,3,-2],![6,7,4,-1],![6,8,5,-1],![8,5,2,-2],![8,5,3,-1],![8,6,3,-1],![8,6,4,-1],![8,7,4,-1],![10,7,4,-1],![10,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 58 (-1),.multiple 41 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 110 1,.multiple 72 1,.multiple 143 1,.multiple 140 1,
.negative,.positive,.multiple 15 (-1),.positive,.multiple 14 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 45 1,.multiple 45 1,.multiple 97 1,.multiple 71 1,.negative,.multiple 74 (-1),.negative,.multiple 46 (-1),.multiple 142 1,.multiple 142 1,.negative,.multiple 43 (-1),
.multiple 30 (-1),.positive,.multiple 47 1,.positive,.negative,.multiple 75 (-1),.multiple 159 1,.multiple 159 1,.negative,.multiple 44 (-1),.multiple 190 1,.multiple 190 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 48 1,.multiple 40 1,.multiple 110 1,.multiple 72 1,.negative,.negative,.negative,.multiple 73 (-1),.multiple 61 (-1),.multiple 42 (-1),.multiple 15 (-1),.positive,
.multiple 14 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 97 1,.multiple 71 1,
.multiple 141 1,.multiple 139 1,.multiple 174 1,.multiple 160 1,.negative,.multiple 43 (-1),.multiple 30 (-1),.positive,.multiple 47 1,.positive,.positive,.positive,
.negative,.multiple 75 (-1),.positive,.negative,.multiple 52 (-1),.negative,.positive,.multiple 59 1,.positive,.multiple 125 1,.multiple 191 (-1),.negative,
.multiple 184 (-1),.negative,.multiple 60 (-1),.multiple 60 (-1),.multiple 3 (-1),.multiple 1 (-1),.multiple 146 (-1),.negative,.multiple 2 (-1),.multiple 2 (-1),.multiple 119 1,.positive,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 123 1,.multiple 183 (-1),.negative,
.multiple 145 (-1),.negative,.multiple 56 1,.multiple 56 1,.multiple 120 1,.positive,.multiple 117 (-1),.negative,.multiple 55 (-1),.negative,.positive,.positive,
.multiple 50 (-1),.negative,.positive,.negative,.positive,.multiple 54 1,.multiple 116 (-1),.negative,.positive,.positive,.multiple 49 (-1),.negative,
.positive,.positive,.positive,.negative,.positive,.multiple 59 1,.positive,.multiple 58 1,.positive,.multiple 125 1,.multiple 184 (-1),.negative,
.multiple 147 (-1),.negative,.multiple 53 1,.positive,.multiple 119 1,.positive,.multiple 144 (-1),.negative,.multiple 118 (-1),.negative,.multiple 51 (-1),.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 57 1,.positive,.multiple 123 1,.multiple 183 (-1),.negative,.multiple 145 (-1),.negative,
.multiple 120 1,.positive,.positive,.positive,.positive,.positive,.multiple 50 (-1),.negative,.positive,.negative,.positive,.multiple 54 1,
.positive,.multiple 121 1,.multiple 116 (-1),.negative,.multiple 2 (-1),.negative,.multiple 4 (-1),.negative,.multiple 1 (-1),.multiple 15 (-1),.multiple 0 (-1),.multiple 14 (-1),
.multiple 6 1,.negative,.multiple 9 1,.negative,.multiple 16 1,.multiple 16 1,.multiple 18 1,.multiple 31 1,.multiple 10 1,.negative,.multiple 17 1,.multiple 17 1,
.multiple 19 1,.positive,.positive,.positive,.positive,.negative,.multiple 11 1,.negative,.multiple 8 1,.negative,.multiple 12 1,.multiple 29 (-1),
.multiple 21 1,.negative,.multiple 28 1,.negative,.multiple 32 1,.multiple 32 1,.multiple 33 1,.positive,.multiple 22 1,.negative,.positive,.negative,
.positive,.positive,.multiple 23 1,.negative,.multiple 24 1,.negative,.multiple 25 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.multiple 124 (-1),.negative,.multiple 206 (-1),.negative,.multiple 123 (-1),.multiple 15 (-1),.multiple 122 (-1),.multiple 14 (-1),
.negative,.multiple 67 1,.negative,.multiple 93 1,.multiple 129 1,.multiple 129 1,.multiple 186 1,.multiple 136 1,.negative,.multiple 94 1,.multiple 130 1,.multiple 130 1,
.multiple 207 1,.positive,.positive,.positive,.multiple 109 (-1),.multiple 109 1,.multiple 180 (-1),.multiple 95 1,.multiple 204 (-1),.multiple 69 1,.multiple 179 (-1),.multiple 96 1,
.negative,.multiple 151 1,.negative,.multiple 170 1,.multiple 188 1,.multiple 188 1,.multiple 208 1,.positive,.multiple 201 (-1),.multiple 152 1,.multiple 172 (-1),.multiple 171 1,
.positive,.positive,.multiple 200 (-1),.multiple 153 1,.multiple 199 (-1),.multiple 154 1,.multiple 198 (-1),.multiple 155 1,.multiple 195 (-1),.multiple 192 1,.positive,.positive,
.multiple 194 (-1),.multiple 193 1,.positive,.positive,.positive,.positive,.positive,.multiple 160 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.multiple 158 (-1),.multiple 103 (-1),.multiple 68 (-1),.positive,.negative,.positive,.multiple 98 1,.positive,.multiple 161 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 100 (-1),.negative,.multiple 99 (-1),.negative,
.multiple 91 (-1),.multiple 91 (-1),.multiple 23 1,.negative,.positive,.multiple 78 1,.positive,.multiple 162 1,.multiple 163 (-1),.negative,.multiple 149 (-1),.multiple 149 (-1),
.multiple 85 (-1),.negative,.multiple 63 (-1),.multiple 63 (-1),.positive,.positive,.multiple 117 (-1),.multiple 160 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 126 1,.multiple 76 (-1),.positive,.positive,.multiple 109 (-1),.multiple 109 1,.multiple 105 (-1),.multiple 173 1,.multiple 101 (-1),.multiple 197 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 21 1,.multiple 79 (-1),.multiple 211 (-1),.multiple 65 1,.multiple 202 (-1),.multiple 90 1,
.positive,.positive,.multiple 200 (-1),.multiple 153 1,.multiple 164 (-1),.multiple 196 1,.multiple 88 (-1),.multiple 210 1,.multiple 214 (-1),.multiple 62 1,.positive,.positive,
.multiple 209 (-1),.multiple 148 1,.positive,.positive,.multiple 2 (-1),.negative,.multiple 4 (-1),.negative,.multiple 1 (-1),.multiple 111 (-1),.multiple 0 (-1),.multiple 110 (-1),
.multiple 102 1,.negative,.multiple 105 1,.negative,.multiple 112 1,.multiple 112 1,.multiple 114 1,.multiple 175 1,.multiple 106 1,.negative,.multiple 113 1,.multiple 113 1,
.multiple 115 1,.positive,.positive,.positive,.positive,.negative,.multiple 107 1,.negative,.multiple 104 1,.negative,.multiple 108 1,.multiple 173 (-1),
.multiple 165 1,.negative,.multiple 172 1,.negative,.multiple 176 1,.multiple 176 1,.multiple 177 1,.positive,.multiple 166 1,.negative,.positive,.negative,
.positive,.positive,.multiple 167 1,.negative,.multiple 168 1,.negative,.multiple 169 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.multiple 124 (-1),.negative,.multiple 206 (-1),.negative,.multiple 123 (-1),.multiple 111 (-1),.multiple 122 (-1),.multiple 110 (-1),
.negative,.negative,.negative,.negative,.multiple 181 1,.multiple 181 1,.multiple 205 1,.multiple 203 1,.negative,.negative,.multiple 182 1,.multiple 182 1,
.multiple 213 1,.positive,.positive,.positive,.multiple 13 (-1),.multiple 13 1,.multiple 128 (-1),.negative,.multiple 185 (-1),.negative,.multiple 127 (-1),.multiple 98 (-1),
.negative,.multiple 84 (-1),.negative,.multiple 26 1,.multiple 212 1,.multiple 212 1,.multiple 215 1,.positive,.multiple 134 (-1),.multiple 83 (-1),.multiple 28 (-1),.multiple 27 1,
.positive,.positive,.multiple 133 (-1),.multiple 82 (-1),.multiple 132 (-1),.multiple 81 (-1),.multiple 131 (-1),.multiple 80 (-1),.multiple 37 (-1),.multiple 34 1,.positive,.positive,
.multiple 36 (-1),.multiple 35 1,.positive,.positive,.positive,.positive,.positive,.multiple 74 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.multiple 77 1,.multiple 7 (-1),.positive,.positive,.negative,.positive,.multiple 96 (-1),.positive,.multiple 70 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 89 1,.negative,.multiple 92 1,.negative,
.positive,.positive,.multiple 167 1,.negative,.positive,.multiple 157 (-1),.positive,.multiple 66 (-1),.multiple 64 1,.negative,.multiple 86 1,.multiple 86 1,
.multiple 150 1,.negative,.positive,.positive,.positive,.positive,.multiple 117 (-1),.multiple 74 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 178 1,.positive,.positive,.positive,.multiple 13 (-1),.multiple 13 1,.multiple 9 (-1),.multiple 29 1,.multiple 5 (-1),.multiple 39 1,.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 91 1,.multiple 91 1,.multiple 165 1,.multiple 156 1,.multiple 187 (-1),.negative,.multiple 135 (-1),.negative,
.positive,.positive,.multiple 133 (-1),.multiple 82 (-1),.multiple 20 (-1),.multiple 38 1,.positive,.multiple 138 1,.multiple 189 (-1),.negative,.positive,.positive,
.multiple 137 (-1),.multiple 87 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_5_0.linear,PascalFifth_5_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 5) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_5_0.nonnegative x hx

#print axioms control

end PascalWiring_5_0
