import PascalFifth_11_0

import PascalOneFifth

namespace PascalWiring_11_0

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-2,-6],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,1],![0,1,-1,-5],![0,1,-1,-4],![0,1,-1,-1],![0,1,-1,1],![0,1,0,-1],![0,1,1,-3],![0,1,1,-2],![0,1,1,-1],![0,1,2,-2],![0,1,2,-1],![0,1,3,-1],![0,2,-1,-6],![0,2,-1,-4],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,-1],![0,2,-1,0],![0,2,-1,2],![0,2,0,-5],![0,2,0,-3],![0,2,0,-1],![0,2,1,-4],![0,2,1,-2],![0,2,2,-1],![0,2,3,-2],![0,2,4,-1],![0,3,0,-5],![0,3,0,-4],![0,3,0,-2],![0,3,0,-1],![0,3,1,-4],![0,3,1,-3],![0,3,1,-2],![0,3,1,-1],![0,3,2,-3],![0,3,3,-2],![0,3,4,-1],![0,3,5,-1],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-1,-1,-3],![1,-1,-1,-2],![1,-1,-1,2],![1,0,0,-3],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,1],![1,1,-1,2],![1,1,0,-3],![1,1,1,-2],![1,1,1,-1],![1,1,2,-1],![1,2,2,-1],![2,-1,-4,-5],![2,-1,-4,-2],![2,-1,-4,1],![2,-1,-3,-4],![2,-1,-3,1],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,0],![2,-1,-2,3],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-1],![2,-1,0,1],![2,-1,1,-4],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,-1],![2,-1,1,1],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,1],![2,-1,2,4],![2,0,-3,-4],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-2,1],![2,0,-1,-2],![2,0,-1,-1],![2,0,-1,2],![2,0,-1,4],![2,0,0,-3],![2,0,1,-4],![2,0,1,-2],![2,0,2,-1],![2,0,3,-1],![2,1,-2,-6],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,1],![2,1,-1,-5],![2,1,-1,-4],![2,1,-1,-1],![2,1,-1,1],![2,1,0,-1],![2,1,1,-3],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,2,-1],![2,1,3,-1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,3,2,-1],![2,4,1,-2],![2,4,2,-1],![2,4,3,-2],![2,5,2,-2],![2,5,3,-1],![2,5,4,-1],![3,0,0,-1],![3,1,1,-2],![3,1,1,-1],![3,2,2,-1],![3,3,0,-2],![3,3,0,-1],![3,3,1,-2],![3,3,1,-1],![3,3,2,-1],![4,1,-2,-4],![4,1,-2,-1],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-1],![4,1,-1,1],![4,1,-1,2],![4,1,-1,3],![4,1,-1,4],![4,1,0,-1],![4,1,1,-2],![4,1,2,-3],![4,1,3,-1],![4,1,4,-1],![4,2,-1,-6],![4,2,-1,-4],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,2],![4,2,0,-5],![4,2,0,-3],![4,2,0,-1],![4,2,1,-4],![4,2,1,-2],![4,2,2,-1],![4,2,3,-2],![4,2,4,-1],![4,3,0,-1],![4,3,1,-1],![4,3,2,-2],![4,3,2,-1],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,2,-1],![4,5,3,-1],![4,6,3,-1],![4,6,4,-1],![4,7,4,-1],![4,7,5,-1],![5,2,2,-1],![5,5,2,-1],![6,3,0,-5],![6,3,0,-4],![6,3,0,-2],![6,3,0,-1],![6,3,1,-4],![6,3,1,-3],![6,3,1,-2],![6,3,1,-1],![6,3,2,-3],![6,3,3,-2],![6,3,4,-1],![6,3,5,-1],![6,4,1,-2],![6,4,2,-1],![6,4,3,-2],![6,5,2,-1],![6,5,3,-1],![8,5,2,-2],![8,5,3,-1],![8,5,4,-1],![8,6,3,-1],![8,6,4,-1],![10,7,4,-1],![10,7,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 63 (-1),.multiple 55 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 127 1,.multiple 122 1,.multiple 148 1,.multiple 145 1,
.negative,.positive,.multiple 1 (-1),.positive,.multiple 0 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 59 1,.multiple 59 1,.multiple 126 1,.multiple 121 1,.negative,.multiple 124 (-1),.negative,.multiple 60 (-1),.multiple 147 1,.multiple 147 1,.negative,.multiple 57 (-1),
.multiple 2 (-1),.positive,.multiple 61 1,.positive,.negative,.multiple 125 (-1),.multiple 182 1,.multiple 182 1,.negative,.multiple 58 (-1),.multiple 192 1,.multiple 192 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 62 1,.multiple 54 1,.multiple 127 1,.multiple 122 1,.negative,.negative,.negative,.multiple 123 (-1),.multiple 65 (-1),.multiple 56 (-1),.multiple 1 (-1),.positive,
.multiple 0 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 126 1,.multiple 121 1,
.multiple 146 1,.multiple 144 1,.multiple 184 1,.multiple 183 1,.negative,.multiple 57 (-1),.multiple 2 (-1),.positive,.multiple 61 1,.positive,.positive,.positive,
.negative,.multiple 125 (-1),.positive,.negative,.multiple 48 (-1),.negative,.positive,.multiple 64 1,.positive,.multiple 129 1,.multiple 191 (-1),.negative,
.multiple 175 (-1),.negative,.multiple 66 (-1),.multiple 66 (-1),.multiple 30 (-1),.multiple 13 (-1),.multiple 142 (-1),.negative,.multiple 14 (-1),.multiple 14 (-1),.multiple 79 1,.positive,
.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 116 1,.multiple 159 (-1),.negative,
.multiple 141 (-1),.negative,.multiple 52 1,.multiple 52 1,.multiple 80 1,.positive,.multiple 77 (-1),.negative,.multiple 51 (-1),.negative,.positive,.positive,
.multiple 46 (-1),.negative,.positive,.negative,.positive,.multiple 50 1,.multiple 76 (-1),.negative,.positive,.positive,.multiple 45 (-1),.negative,
.positive,.positive,.positive,.negative,.positive,.multiple 64 1,.positive,.multiple 63 1,.positive,.multiple 129 1,.multiple 175 (-1),.negative,
.multiple 143 (-1),.negative,.multiple 49 1,.positive,.multiple 79 1,.positive,.multiple 140 (-1),.negative,.multiple 78 (-1),.negative,.multiple 47 (-1),.negative,
.positive,.negative,.positive,.negative,.positive,.multiple 53 1,.positive,.multiple 116 1,.multiple 159 (-1),.negative,.multiple 141 (-1),.negative,
.multiple 80 1,.positive,.positive,.positive,.positive,.positive,.multiple 46 (-1),.negative,.positive,.negative,.positive,.multiple 50 1,
.positive,.multiple 101 1,.multiple 76 (-1),.negative,.multiple 14 (-1),.negative,.multiple 42 (-1),.negative,.multiple 13 (-1),.multiple 1 (-1),.multiple 12 (-1),.multiple 0 (-1),
.negative,.multiple 3 1,.negative,.multiple 7 1,.multiple 15 1,.multiple 15 1,.multiple 31 1,.multiple 17 1,.negative,.multiple 8 1,.multiple 16 1,.multiple 16 1,
.multiple 43 1,.positive,.positive,.positive,.multiple 11 (-1),.multiple 11 1,.multiple 29 (-1),.multiple 9 1,.multiple 41 (-1),.multiple 5 1,.multiple 28 (-1),.multiple 10 1,
.negative,.multiple 18 1,.negative,.multiple 25 1,.multiple 32 1,.multiple 32 1,.multiple 44 1,.positive,.multiple 40 (-1),.multiple 19 1,.multiple 27 (-1),.multiple 26 1,
.positive,.positive,.multiple 39 (-1),.multiple 20 1,.multiple 38 (-1),.multiple 21 1,.multiple 37 (-1),.multiple 22 1,.multiple 36 (-1),.multiple 33 1,.positive,.positive,
.multiple 35 (-1),.multiple 34 1,.positive,.positive,.multiple 117 (-1),.negative,.multiple 202 (-1),.negative,.multiple 116 (-1),.multiple 1 (-1),.multiple 115 (-1),.multiple 0 (-1),
.negative,.multiple 106 1,.negative,.multiple 110 1,.multiple 118 1,.multiple 118 1,.multiple 176 1,.multiple 120 1,.negative,.multiple 111 1,.multiple 119 1,.multiple 119 1,
.multiple 203 1,.positive,.positive,.positive,.multiple 114 (-1),.multiple 114 1,.multiple 174 (-1),.multiple 112 1,.multiple 201 (-1),.multiple 108 1,.multiple 173 (-1),.multiple 113 1,
.negative,.multiple 163 1,.negative,.multiple 170 1,.multiple 177 1,.multiple 177 1,.multiple 204 1,.positive,.multiple 200 (-1),.multiple 164 1,.multiple 172 (-1),.multiple 171 1,
.positive,.positive,.multiple 199 (-1),.multiple 165 1,.multiple 198 (-1),.multiple 166 1,.multiple 197 (-1),.multiple 167 1,.multiple 196 (-1),.multiple 193 1,.positive,.positive,
.multiple 195 (-1),.multiple 194 1,.positive,.positive,.positive,.positive,.positive,.multiple 183 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.negative,.multiple 178 (-1),.multiple 74 (-1),.multiple 107 (-1),.multiple 11 (-1),.multiple 11 1,.positive,.multiple 131 1,.positive,.multiple 185 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 138 (-1),.negative,.multiple 135 (-1),.negative,
.multiple 95 (-1),.multiple 95 (-1),.multiple 39 (-1),.multiple 20 1,.multiple 88 1,.multiple 134 1,.positive,.multiple 187 1,.multiple 189 (-1),.negative,.multiple 150 (-1),.multiple 150 (-1),
.multiple 137 (-1),.multiple 91 (-1),.multiple 68 (-1),.multiple 68 (-1),.positive,.positive,.multiple 77 (-1),.multiple 183 1,.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 81 1,.multiple 130 (-1),.positive,.multiple 4 (-1),.multiple 114 (-1),.multiple 114 1,.multiple 97 (-1),.multiple 179 1,.multiple 72 (-1),.multiple 208 1,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 211 (-1),.multiple 92 1,.multiple 206 (-1),.multiple 94 1,
.positive,.positive,.multiple 199 (-1),.multiple 165 1,.multiple 152 (-1),.multiple 205 1,.multiple 70 (-1),.multiple 213 1,.multiple 215 (-1),.multiple 67 1,.multiple 90 1,.multiple 90 1,
.multiple 210 (-1),.multiple 149 1,.positive,.positive,.multiple 14 (-1),.negative,.multiple 42 (-1),.negative,.multiple 13 (-1),.multiple 128 (-1),.multiple 12 (-1),.multiple 127 (-1),
.multiple 73 1,.negative,.multiple 97 1,.negative,.multiple 132 1,.multiple 132 1,.multiple 136 1,.multiple 186 1,.multiple 98 1,.negative,.multiple 133 1,.multiple 133 1,
.multiple 139 1,.positive,.positive,.positive,.positive,.negative,.multiple 99 1,.negative,.multiple 75 1,.negative,.multiple 100 1,.multiple 179 (-1),
.multiple 153 1,.negative,.multiple 172 1,.negative,.multiple 188 1,.multiple 188 1,.multiple 190 1,.positive,.multiple 154 1,.negative,.positive,.negative,
.positive,.positive,.multiple 155 1,.negative,.multiple 156 1,.negative,.multiple 157 1,.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.multiple 117 (-1),.negative,.multiple 202 (-1),.negative,.multiple 116 (-1),.multiple 128 (-1),.multiple 115 (-1),.multiple 127 (-1),
.negative,.negative,.negative,.negative,.multiple 180 1,.multiple 180 1,.multiple 207 1,.multiple 209 1,.negative,.negative,.multiple 181 1,.multiple 181 1,
.multiple 212 1,.positive,.positive,.positive,.positive,.negative,.multiple 103 (-1),.negative,.multiple 160 (-1),.negative,.multiple 102 (-1),.multiple 131 (-1),
.multiple 87 (-1),.negative,.multiple 27 1,.negative,.multiple 214 1,.multiple 214 1,.multiple 216 1,.positive,.multiple 86 (-1),.negative,.positive,.negative,
.positive,.positive,.multiple 85 (-1),.negative,.multiple 84 (-1),.negative,.multiple 83 (-1),.negative,.positive,.negative,.positive,.positive,
.positive,.negative,.positive,.positive,.positive,.positive,.positive,.multiple 124 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 82 (-1),.positive,.positive,.positive,.positive,.negative,.positive,.multiple 113 (-1),.positive,.multiple 109 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.multiple 87 (-1),.multiple 23 1,.multiple 71 1,.negative,.multiple 96 1,.negative,
.positive,.positive,.multiple 155 1,.negative,.positive,.multiple 169 (-1),.positive,.multiple 93 (-1),.multiple 69 1,.negative,.positive,.positive,
.multiple 151 1,.negative,.positive,.positive,.positive,.positive,.multiple 77 (-1),.multiple 124 (-1),.positive,.positive,.positive,.positive,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,
.multiple 158 1,.positive,.positive,.positive,.positive,.negative,.positive,.multiple 10 (-1),.positive,.multiple 6 (-1),.positive,.positive,
.negative,.negative,.negative,.negative,.multiple 95 1,.multiple 95 1,.multiple 153 1,.multiple 168 1,.multiple 161 (-1),.negative,.multiple 104 (-1),.negative,
.positive,.positive,.multiple 85 (-1),.negative,.positive,.multiple 24 (-1),.positive,.multiple 105 1,.multiple 162 (-1),.negative,.positive,.positive,
.multiple 89 (-1),.negative,.positive,.positive]

def target : Form := ⟨PascalFifth_11_0.linear,PascalFifth_11_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 11) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_11_0.nonnegative x hx

#print axioms control

end PascalWiring_11_0
