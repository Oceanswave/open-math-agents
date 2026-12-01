import PascalFifth_2_0

import PascalOneFifth

namespace PascalWiring_2_0

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,0,1,-2],![0,0,1,-1],![0,0,2,-1],![0,1,-5,-3],![0,1,-4,-2],![0,1,-3,-3],![0,1,-3,-2],![0,1,-2,0],![0,1,-1,0],![0,1,-1,1],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,2,-2],![0,2,-4,-3],![0,2,-3,-2],![0,2,-3,2],![0,2,-2,-3],![0,2,-2,-1],![0,2,-1,-3],![0,2,-1,-2],![0,2,-1,0],![0,2,-1,2],![0,2,0,-3],![0,2,0,-1],![0,2,1,-3],![0,2,1,-2],![0,2,3,-2],![0,2,3,-1],![0,2,4,-1],![0,3,-2,-3],![0,3,-2,-2],![0,3,-2,3],![0,3,-1,-3],![0,3,-1,-2],![0,3,-1,3],![0,3,0,-2],![0,3,0,-1],![0,3,1,-3],![0,3,1,-2],![0,3,2,-3],![0,3,2,-2],![0,3,4,-2],![0,3,5,-1],![1,-2,-3,0],![1,-2,-2,0],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,1,-2,-3],![1,1,-2,-2],![1,1,-2,-1],![1,1,-2,0],![1,1,-2,1],![1,1,-1,-3],![1,1,-1,-1],![1,1,-1,0],![1,1,-1,2],![1,1,0,-3],![1,1,0,-2],![1,1,1,-2],![1,1,2,-1],![1,2,-1,0],![2,-1,-5,-3],![2,-1,-5,1],![2,-1,-3,-1],![2,-1,-3,0],![2,-1,-2,-3],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-2,2],![2,-1,-2,3],![2,-1,-1,-2],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-3],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,-1,4,-2],![2,-1,4,3],![2,0,-4,1],![2,0,-3,-2],![2,0,-3,0],![2,0,-3,1],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,-2],![2,0,-1,2],![2,0,-1,3],![2,0,0,-1],![2,0,1,-3],![2,0,1,-2],![2,0,3,-1],![2,0,4,-1],![2,1,-5,-3],![2,1,-4,-2],![2,1,-3,-3],![2,1,-3,-2],![2,1,-2,0],![2,1,-1,0],![2,1,-1,1],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,2,-2],![2,2,-2,1],![2,2,-1,-3],![2,2,-1,-2],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,-1,2],![2,2,0,-3],![2,2,0,-1],![2,2,1,-2],![2,2,1,-1],![2,2,2,-1],![2,3,-2,-3],![2,3,-2,2],![2,3,-1,1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-1],![2,3,2,-2],![2,4,-2,-3],![2,4,-1,-2],![2,4,-1,3],![2,4,0,-3],![2,4,0,-1],![2,4,1,-2],![2,4,3,-2],![2,4,3,-1],![2,5,1,-3],![2,5,2,-2],![2,5,4,-2],![3,0,-2,0],![3,0,-1,0],![3,1,-2,0],![3,1,-1,0],![3,2,-1,0],![3,3,0,-2],![3,3,0,-1],![3,3,1,-1],![3,3,2,-1],![4,1,-4,-3],![4,1,-4,2],![4,1,-2,-1],![4,1,-2,0],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,0],![4,1,-1,2],![4,1,-1,3],![4,1,0,-2],![4,1,0,-1],![4,1,2,-3],![4,1,2,-2],![4,1,5,-1],![4,2,-4,-3],![4,2,-3,-2],![4,2,-3,2],![4,2,-2,-3],![4,2,-2,-1],![4,2,-1,-3],![4,2,-1,-2],![4,2,-1,0],![4,2,-1,2],![4,2,0,-3],![4,2,0,-1],![4,2,1,-3],![4,2,1,-2],![4,2,3,-2],![4,2,3,-1],![4,2,4,-1],![4,3,-2,-3],![4,3,-2,2],![4,3,-1,1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-1],![4,3,2,-2],![4,4,-1,-3],![4,4,1,-2],![4,4,1,-1],![4,4,2,-1],![4,5,0,-3],![4,5,0,-2],![4,5,1,-1],![4,6,1,-3],![4,6,3,-1],![4,6,4,-1],![4,7,2,-3],![4,7,5,-1],![5,2,-1,0],![5,5,2,-1],![6,3,-2,-3],![6,3,-2,-2],![6,3,-2,3],![6,3,-1,-3],![6,3,-1,-2],![6,3,-1,3],![6,3,0,-2],![6,3,0,-1],![6,3,1,-3],![6,3,1,-2],![6,3,2,-3],![6,3,2,-2],![6,3,4,-2],![6,3,5,-1],![6,4,-2,-3],![6,4,-1,-2],![6,4,-1,3],![6,4,0,-3],![6,4,0,-1],![6,4,1,-2],![6,4,3,-2],![6,4,3,-1],![6,5,0,-3],![6,5,0,-2],![6,5,1,-1],![6,6,2,-1],![6,7,2,-2],![6,8,3,-2],![6,8,4,-1],![6,9,4,-2],![6,9,5,-1],![8,5,1,-3],![8,5,2,-2],![8,5,4,-2],![8,6,1,-3],![8,6,3,-1],![8,6,4,-1],![8,7,2,-2],![10,7,2,-3],![10,7,5,-1],![10,8,3,-2],![10,8,4,-1],![12,9,4,-2],![12,9,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 56 (-1),.multiple 45 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 110 1,.multiple 74 1,.multiple 151 1,.multiple 148 1,
.negative,.positive,.multiple 8 (-1),.positive,.multiple 7 (-1),.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 49 1,.multiple 49 1,.multiple 94 1,.multiple 70 1,.negative,.multiple 85 (-1),.negative,.multiple 50 (-1),.multiple 150 1,.multiple 150 1,.negative,.multiple 47 (-1),
.multiple 21 (-1),.positive,.multiple 51 1,.positive,.negative,.multiple 88 (-1),.multiple 159 1,.multiple 159 1,.negative,.multiple 48 (-1),.multiple 205 1,.multiple 205 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 52 1,.multiple 44 1,.multiple 110 1,.multiple 74 1,.negative,.negative,.negative,.multiple 80 (-1),.multiple 66 (-1),.multiple 46 (-1),.multiple 8 (-1),.positive,
.multiple 7 (-1),.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 94 1,.multiple 70 1,
.multiple 149 1,.multiple 147 1,.multiple 177 1,.multiple 162 1,.negative,.multiple 47 (-1),.multiple 21 (-1),.positive,.multiple 51 1,.positive,.positive,.positive,
.negative,.multiple 88 (-1),.negative,.negative,.negative,.negative,.multiple 59 1,.multiple 60 1,.multiple 120 1,.multiple 121 1,.negative,.multiple 206 (-1),
.negative,.multiple 195 (-1),.multiple 55 (-1),.multiple 55 (-1),.positive,.positive,.negative,.multiple 154 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.multiple 119 1,.multiple 122 1,.negative,.multiple 194 (-1),
.negative,.multiple 152 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 126 (-1),.negative,.multiple 63 (-1),.positive,.positive,
.negative,.multiple 64 (-1),.negative,.multiple 0 (-1),.multiple 58 1,.multiple 61 1,.negative,.multiple 124 (-1),.positive,.positive,.negative,.multiple 62 (-1),
.positive,.positive,.negative,.negative,.multiple 59 1,.multiple 60 1,.multiple 54 1,.multiple 56 1,.multiple 120 1,.multiple 121 1,.negative,.multiple 195 (-1),
.negative,.multiple 153 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 155 (-1),.negative,.multiple 128 (-1),.negative,.multiple 65 (-1),
.negative,.multiple 1 (-1),.negative,.multiple 2 (-1),.multiple 53 1,.multiple 57 1,.multiple 119 1,.multiple 122 1,.negative,.multiple 194 (-1),.negative,.multiple 152 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 64 (-1),.negative,.multiple 0 (-1),.multiple 58 1,.multiple 61 1,
.multiple 118 1,.multiple 123 1,.negative,.multiple 124 (-1),.negative,.negative,.negative,.negative,.multiple 1 1,.multiple 8 (-1),.multiple 2 1,.multiple 7 (-1),
.multiple 3 1,.multiple 43 (-1),.multiple 4 1,.multiple 29 (-1),.multiple 9 1,.multiple 9 1,.positive,.positive,.multiple 6 1,.multiple 28 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 12 1,.multiple 12 (-1),.multiple 11 1,.multiple 24 (-1),.multiple 10 1,.multiple 37 (-1),.multiple 13 1,.multiple 18 (-1),
.multiple 14 1,.multiple 42 (-1),.multiple 15 1,.multiple 27 (-1),.positive,.positive,.positive,.positive,.multiple 17 1,.multiple 41 (-1),.multiple 20 1,.multiple 26 (-1),
.positive,.positive,.multiple 19 1,.multiple 39 (-1),.multiple 23 1,.multiple 36 (-1),.multiple 25 1,.multiple 34 (-1),.multiple 30 1,.multiple 40 (-1),.positive,.positive,
.multiple 33 1,.multiple 38 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 122 (-1),.multiple 8 (-1),.multiple 117 (-1),.multiple 7 (-1),
.negative,.multiple 68 1,.negative,.multiple 92 1,.multiple 131 1,.multiple 131 1,.positive,.positive,.negative,.multiple 95 1,.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.multiple 81 1,.multiple 187 (-1),.positive,
.negative,.multiple 157 1,.negative,.multiple 172 1,.positive,.positive,.positive,.positive,.negative,.multiple 160 1,.negative,.multiple 178 1,
.positive,.positive,.negative,.multiple 163 1,.negative,.positive,.multiple 223 (-1),.positive,.negative,.multiple 209 1,.positive,.positive,
.negative,.multiple 212 1,.positive,.positive,.multiple 125 1,.positive,.multiple 193 1,.multiple 162 1,.multiple 195 1,.positive,.multiple 232 1,.positive,
.negative,.multiple 237 (-1),.negative,.multiple 235 (-1),.multiple 231 (-1),.multiple 231 (-1),.multiple 230 (-1),.multiple 225 (-1),.negative,.multiple 201 (-1),.multiple 190 (-1),.multiple 190 (-1),
.multiple 186 (-1),.multiple 158 (-1),.multiple 108 (-1),.multiple 69 (-1),.multiple 12 1,.multiple 12 (-1),.multiple 132 1,.positive,.multiple 197 1,.positive,.multiple 233 1,.positive,
.negative,.multiple 236 (-1),.negative,.multiple 234 (-1),.multiple 222 (-1),.multiple 222 (-1),.multiple 221 (-1),.multiple 208 (-1),.negative,.multiple 145 (-1),.negative,.multiple 141 (-1),
.multiple 93 (-1),.multiple 93 (-1),.multiple 19 1,.multiple 39 (-1),.multiple 139 1,.multiple 82 1,.multiple 200 1,.positive,.negative,.multiple 203 (-1),.multiple 156 (-1),.multiple 156 (-1),
.multiple 86 (-1),.multiple 144 (-1),.multiple 67 (-1),.multiple 67 (-1),.negative,.positive,.negative,.multiple 162 1,.multiple 127 1,.positive,.multiple 196 1,.positive,
.negative,.multiple 204 (-1),.negative,.multiple 202 (-1),.multiple 191 (-1),.multiple 191 (-1),.multiple 114 (-1),.multiple 180 (-1),.negative,.multiple 143 (-1),.multiple 115 (-1),.multiple 115 (-1),
.positive,.multiple 73 (-1),.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 135 1,.positive,
.negative,.multiple 146 (-1),.negative,.multiple 142 (-1),.multiple 98 (-1),.multiple 98 (-1),.positive,.multiple 72 (-1),.negative,.multiple 75 1,.negative,.multiple 99 1,
.positive,.positive,.negative,.multiple 163 1,.negative,.positive,.multiple 100 (-1),.positive,.negative,.multiple 76 1,.positive,.positive,
.negative,.multiple 164 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 1 1,.multiple 111 (-1),.multiple 2 1,.multiple 110 (-1),
.multiple 106 1,.multiple 220 (-1),.multiple 107 1,.multiple 185 (-1),.multiple 112 1,.multiple 112 1,.positive,.positive,.multiple 109 1,.multiple 184 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 115 1,.multiple 115 (-1),.multiple 114 1,.multiple 180 (-1),.multiple 113 1,.multiple 214 (-1),.multiple 116 1,.multiple 174 (-1),
.multiple 170 1,.multiple 219 (-1),.multiple 171 1,.multiple 183 (-1),.positive,.positive,.positive,.positive,.multiple 173 1,.multiple 218 (-1),.multiple 176 1,.multiple 182 (-1),
.positive,.positive,.multiple 175 1,.multiple 216 (-1),.multiple 179 1,.multiple 213 (-1),.multiple 181 1,.multiple 211 (-1),.multiple 207 1,.multiple 217 (-1),.positive,.positive,
.multiple 210 1,.multiple 215 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 122 (-1),.multiple 111 (-1),.multiple 117 (-1),.multiple 110 (-1),
.negative,.multiple 169 (-1),.negative,.multiple 105 (-1),.multiple 188 1,.multiple 188 1,.positive,.positive,.negative,.multiple 104 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.negative,.positive,.negative,.multiple 101 (-1),.negative,.multiple 166 (-1),.multiple 130 (-1),.multiple 97 (-1),
.negative,.multiple 90 (-1),.negative,.multiple 16 1,.positive,.positive,.positive,.positive,.negative,.multiple 87 (-1),.negative,.multiple 22 1,
.positive,.positive,.negative,.multiple 84 (-1),.negative,.multiple 78 (-1),.multiple 138 (-1),.multiple 77 (-1),.negative,.multiple 32 1,.positive,.positive,
.negative,.multiple 35 1,.positive,.positive,.multiple 125 1,.positive,.multiple 193 1,.multiple 85 (-1),.multiple 195 1,.positive,.multiple 232 1,.positive,
.negative,.multiple 250 (-1),.negative,.multiple 248 (-1),.multiple 199 (-1),.multiple 199 (-1),.multiple 198 (-1),.multiple 140 (-1),.negative,.multiple 242 (-1),.multiple 133 (-1),.multiple 133 (-1),
.multiple 129 (-1),.multiple 89 1,.multiple 5 (-1),.positive,.multiple 115 1,.multiple 115 (-1),.multiple 189 1,.multiple 101 (-1),.multiple 229 1,.multiple 79 (-1),.multiple 244 1,.positive,
.negative,.multiple 249 (-1),.negative,.multiple 247 (-1),.multiple 137 (-1),.multiple 137 (-1),.multiple 136 (-1),.multiple 31 (-1),.multiple 96 1,.multiple 239 (-1),.multiple 98 1,.multiple 226 (-1),
.positive,.positive,.multiple 175 1,.multiple 216 (-1),.multiple 224 1,.multiple 165 (-1),.multiple 241 1,.multiple 77 (-1),.multiple 71 1,.multiple 245 (-1),.multiple 91 1,.multiple 91 1,
.multiple 161 1,.multiple 238 (-1),.positive,.positive,.negative,.positive,.negative,.multiple 85 (-1),.multiple 127 1,.positive,.multiple 196 1,.positive,
.negative,.multiple 246 (-1),.negative,.multiple 243 (-1),.multiple 134 (-1),.multiple 134 (-1),.multiple 11 (-1),.multiple 24 (-1),.negative,.multiple 228 (-1),.multiple 12 (-1),.multiple 12 (-1),
.positive,.positive,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 192 1,.positive,
.negative,.multiple 240 (-1),.negative,.multiple 227 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 168 (-1),.negative,.multiple 103 (-1),
.positive,.positive,.negative,.multiple 84 (-1),.negative,.positive,.multiple 102 1,.positive,.negative,.multiple 167 (-1),.positive,.positive,
.negative,.multiple 83 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_2_0.linear,PascalFifth_2_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 2) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_2_0.nonnegative x hx

#print axioms control

end PascalWiring_2_0
