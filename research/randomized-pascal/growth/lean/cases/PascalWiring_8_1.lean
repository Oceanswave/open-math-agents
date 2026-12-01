import PascalFifth_8_1

import PascalOneFifth

namespace PascalWiring_8_1

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,0],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-1,-3],![0,2,-1,0],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,2,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,4,1,-3],![0,5,2,-3],![0,5,3,-2],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,2],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,0,-3],![1,0,0,-2],![1,1,-2,0],![1,1,1,-2],![1,2,-1,0],![1,2,2,-1],![2,-4,-5,-3],![2,-4,-2,-3],![2,-3,-4,-2],![2,-3,-2,-3],![2,-3,-2,2],![2,-3,-1,-2],![2,-3,-1,3],![2,-2,-5,-3],![2,-2,-5,1],![2,-2,-4,1],![2,-2,-3,-3],![2,-2,-3,-2],![2,-2,-2,1],![2,-2,-1,1],![2,-2,0,-3],![2,-2,0,-1],![2,-2,0,1],![2,-2,0,3],![2,-2,1,-3],![2,-2,1,2],![2,-2,1,3],![2,-1,-3,-2],![2,-1,-3,0],![2,-1,-3,1],![2,-1,-2,0],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,0,-3,-1],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,0],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,2],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,2],![2,1,-1,3],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,3,-2],![2,1,3,-1],![2,1,4,-2],![2,2,-1,-2],![2,2,0,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-3],![2,3,1,-2],![2,3,2,-2],![2,4,1,-3],![2,4,1,-2],![2,5,2,-2],![2,5,3,-1],![2,6,4,-1],![2,7,4,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-1],![3,2,-1,0],![3,2,2,-1],![4,-2,-4,-3],![4,-1,-4,-3],![4,-1,-4,2],![4,-1,-3,-2],![4,-1,-3,2],![4,-1,-2,-3],![4,-1,-2,2],![4,-1,-1,-3],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,-3],![4,-1,1,2],![4,-1,2,-3],![4,-1,2,2],![4,-1,2,3],![4,0,-2,-3],![4,0,-2,-1],![4,0,-1,1],![4,0,1,-1],![4,1,-2,-1],![4,1,-2,0],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,0],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,3,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,-1,3],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,4,-1],![4,2,5,-1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-3],![4,3,1,-2],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,5,3,-2],![4,5,3,-1],![4,6,4,-1],![4,8,5,-1],![5,2,-1,0],![5,2,2,-1],![6,0,-2,-3],![6,1,-2,-3],![6,1,-2,-2],![6,1,-2,3],![6,1,-1,-2],![6,1,-1,3],![6,1,0,-3],![6,1,0,-2],![6,1,2,-2],![6,1,3,-2],![6,1,4,-2],![6,2,-1,-3],![6,2,-1,-2],![6,2,-1,3],![6,2,0,-3],![6,2,0,-1],![6,2,1,-1],![6,2,2,-1],![6,2,4,-1],![6,2,5,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,4,1,-3],![6,4,1,-2],![6,5,2,-3],![6,5,2,-2],![6,5,3,-2],![6,5,3,-1],![6,7,4,-2],![6,8,5,-1],![8,3,1,-3],![8,3,2,-2],![8,4,1,-3],![8,5,2,-2],![8,5,3,-1],![8,6,4,-1],![8,7,4,-2],![10,5,2,-3],![10,5,3,-2],![10,6,4,-1],![10,8,5,-1],![12,7,4,-2],![12,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 25 (-1),.multiple 40 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 68 1,.multiple 99 1,.multiple 129 1,.multiple 135 1,
.positive,.negative,.positive,.multiple 3 (-1),.positive,.multiple 1 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 30 1,.multiple 30 1,.multiple 66 1,.multiple 88 1,.multiple 81 (-1),.negative,.multiple 35 (-1),.negative,.multiple 133 1,.multiple 133 1,.multiple 28 (-1),.negative,
.positive,.multiple 10 (-1),.positive,.multiple 36 1,.multiple 85 (-1),.negative,.multiple 159 1,.multiple 159 1,.multiple 29 (-1),.negative,.multiple 191 1,.multiple 191 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 21 1,.multiple 37 1,.multiple 68 1,.multiple 99 1,.negative,.negative,.multiple 77 (-1),.negative,.multiple 27 (-1),.multiple 42 (-1),.positive,.multiple 3 (-1),
.positive,.multiple 1 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 66 1,.multiple 88 1,
.multiple 128 1,.multiple 132 1,.multiple 163 1,.multiple 171 1,.multiple 28 (-1),.negative,.positive,.multiple 10 (-1),.positive,.multiple 36 1,.positive,.positive,
.multiple 85 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 32 1,.multiple 33 1,.multiple 71 1,.multiple 72 1,.negative,.multiple 192 (-1),
.negative,.multiple 168 (-1),.multiple 24 (-1),.multiple 24 (-1),.positive,.positive,.negative,.multiple 134 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 8 (-1),.negative,.multiple 14 (-1),.multiple 70 1,.multiple 73 1,.negative,.multiple 167 (-1),
.negative,.multiple 130 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 108 (-1),.negative,.multiple 39 (-1),.positive,.positive,
.negative,.multiple 41 (-1),.negative,.multiple 7 (-1),.multiple 31 1,.multiple 34 1,.negative,.multiple 93 (-1),.positive,.positive,.negative,.multiple 38 (-1),
.positive,.positive,.negative,.negative,.multiple 32 1,.multiple 33 1,.multiple 23 1,.multiple 25 1,.multiple 71 1,.multiple 72 1,.negative,.multiple 168 (-1),
.negative,.multiple 131 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 136 (-1),.negative,.multiple 116 (-1),.negative,.multiple 43 (-1),
.negative,.multiple 8 (-1),.negative,.multiple 14 (-1),.multiple 22 1,.multiple 26 1,.multiple 70 1,.multiple 73 1,.negative,.multiple 167 (-1),.negative,.multiple 130 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 41 (-1),.negative,.multiple 7 (-1),.multiple 31 1,.multiple 34 1,
.multiple 69 1,.multiple 74 1,.negative,.multiple 93 (-1),.negative,.positive,.negative,.multiple 10 1,.multiple 73 (-1),.positive,.multiple 56 (-1),.positive,
.negative,.multiple 52 1,.negative,.multiple 53 1,.multiple 57 1,.multiple 57 1,.multiple 147 1,.multiple 60 1,.negative,.multiple 67 1,.multiple 78 1,.multiple 78 1,
.positive,.multiple 86 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 143 (-1),.positive,
.negative,.multiple 139 1,.negative,.multiple 141 1,.multiple 150 1,.multiple 150 1,.positive,.multiple 152 1,.negative,.multiple 160 1,.negative,.multiple 164 1,
.positive,.positive,.negative,.multiple 172 1,.negative,.positive,.multiple 198 (-1),.positive,.negative,.multiple 196 1,.positive,.positive,
.negative,.multiple 206 1,.positive,.positive,.multiple 94 1,.positive,.multiple 144 1,.multiple 171 1,.multiple 168 1,.positive,.multiple 210 1,.positive,
.negative,.multiple 212 (-1),.negative,.multiple 211 (-1),.multiple 209 (-1),.multiple 209 (-1),.multiple 200 (-1),.multiple 208 (-1),.negative,.multiple 169 (-1),.multiple 166 (-1),.multiple 166 (-1),
.multiple 142 (-1),.multiple 158 (-1),.multiple 54 (-1),.multiple 87 (-1),.negative,.positive,.multiple 75 1,.positive,.multiple 145 1,.positive,.multiple 201 1,.positive,
.negative,.multiple 203 (-1),.negative,.multiple 202 (-1),.multiple 197 (-1),.multiple 197 (-1),.multiple 193 (-1),.multiple 195 (-1),.negative,.multiple 84 (-1),.negative,.multiple 80 (-1),
.multiple 65 (-1),.multiple 65 (-1),.negative,.multiple 11 1,.multiple 58 1,.positive,.multiple 149 1,.positive,.negative,.multiple 151 (-1),.multiple 138 (-1),.multiple 138 (-1),
.negative,.multiple 62 (-1),.multiple 51 (-1),.multiple 51 (-1),.negative,.positive,.negative,.multiple 171 1,.multiple 109 1,.positive,.multiple 177 1,.positive,
.negative,.multiple 179 (-1),.negative,.multiple 178 (-1),.multiple 176 (-1),.multiple 176 (-1),.multiple 106 (-1),.multiple 175 (-1),.negative,.multiple 112 (-1),.multiple 107 (-1),.multiple 107 (-1),
.positive,.multiple 98 (-1),.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 110 1,.positive,
.negative,.multiple 113 (-1),.negative,.multiple 111 (-1),.multiple 102 (-1),.multiple 102 (-1),.positive,.multiple 97 (-1),.negative,.multiple 100 1,.negative,.multiple 103 1,
.positive,.positive,.negative,.multiple 172 1,.negative,.positive,.multiple 104 (-1),.positive,.negative,.multiple 101 1,.positive,.positive,
.negative,.multiple 173 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 8 1,.multiple 91 (-1),.multiple 14 1,.multiple 68 (-1),
.multiple 44 1,.multiple 223 (-1),.multiple 46 1,.multiple 189 (-1),.multiple 92 1,.multiple 92 1,.positive,.positive,.multiple 55 1,.multiple 188 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 107 1,.multiple 107 (-1),.multiple 106 1,.multiple 175 (-1),.multiple 105 1,.multiple 214 (-1),.multiple 121 1,.multiple 155 (-1),
.multiple 137 1,.multiple 222 (-1),.multiple 140 1,.multiple 187 (-1),.positive,.positive,.positive,.positive,.multiple 154 1,.multiple 219 (-1),.multiple 162 1,.multiple 183 (-1),
.positive,.positive,.multiple 161 1,.multiple 217 (-1),.multiple 174 1,.multiple 213 (-1),.multiple 182 1,.multiple 205 (-1),.multiple 194 1,.multiple 218 (-1),.positive,.positive,
.multiple 204 1,.multiple 216 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 73 (-1),.multiple 91 (-1),.multiple 56 (-1),.multiple 68 (-1),
.negative,.multiple 190 (-1),.negative,.multiple 126 (-1),.multiple 156 1,.multiple 156 1,.positive,.positive,.negative,.multiple 125 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 6 1,.multiple 6 (-1),.multiple 79 (-1),.multiple 115 (-1),.multiple 148 (-1),.multiple 181 (-1),.multiple 48 (-1),.multiple 90 (-1),
.negative,.multiple 127 (-1),.negative,.multiple 20 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 124 (-1),.multiple 2 1,.multiple 17 (-1),
.positive,.positive,.multiple 83 (-1),.multiple 123 (-1),.multiple 61 (-1),.multiple 117 (-1),.multiple 50 (-1),.multiple 114 (-1),.multiple 0 1,.multiple 19 (-1),.positive,.positive,
.multiple 9 1,.multiple 18 (-1),.positive,.positive,.multiple 94 1,.negative,.multiple 144 1,.negative,.multiple 168 1,.positive,.multiple 210 1,.positive,
.negative,.multiple 236 (-1),.negative,.multiple 233 (-1),.multiple 157 (-1),.multiple 157 (-1),.multiple 146 (-1),.multiple 59 (-1),.negative,.multiple 228 (-1),.multiple 76 (-1),.multiple 76 (-1),
.multiple 47 (-1),.positive,.positive,.positive,.multiple 107 1,.multiple 107 (-1),.multiple 165 1,.multiple 115 (-1),.multiple 199 1,.multiple 118 (-1),.multiple 225 1,.positive,
.negative,.multiple 235 (-1),.negative,.multiple 232 (-1),.multiple 49 (-1),.multiple 49 (-1),.multiple 45 (-1),.positive,.multiple 89 1,.multiple 227 (-1),.multiple 102 1,.multiple 215 (-1),
.positive,.positive,.multiple 161 1,.multiple 217 (-1),.multiple 207 1,.multiple 180 (-1),.multiple 224 1,.multiple 114 (-1),.multiple 96 1,.multiple 231 (-1),.positive,.positive,
.multiple 170 1,.multiple 226 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 109 1,.positive,.multiple 177 1,.positive,
.negative,.multiple 234 (-1),.negative,.multiple 229 (-1),.multiple 95 (-1),.multiple 95 (-1),.positive,.positive,.negative,.multiple 221 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 6 1,.multiple 6 (-1),.multiple 5 1,.multiple 13 (-1),.multiple 4 1,.multiple 16 (-1),.multiple 184 1,.positive,
.negative,.multiple 230 (-1),.negative,.multiple 220 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 186 (-1),.multiple 82 (-1),.multiple 120 (-1),
.positive,.positive,.multiple 83 (-1),.multiple 123 (-1),.multiple 12 1,.multiple 15 (-1),.multiple 119 1,.multiple 63 1,.multiple 153 (-1),.multiple 185 (-1),.positive,.positive,
.multiple 64 (-1),.multiple 122 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_8_1.linear,PascalFifth_8_1.fs⟩

theorem correct : compresses (raw (PascalData.ranks 8) 1) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_8_1.nonnegative x hx

#print axioms control

end PascalWiring_8_1
