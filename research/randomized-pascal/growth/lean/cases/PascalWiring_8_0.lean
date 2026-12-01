import PascalFifth_8_0

import PascalOneFifth

namespace PascalWiring_8_0

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-2,2],![0,1,-2,3],![0,1,-1,-2],![0,1,-1,0],![0,1,-1,2],![0,1,-1,3],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,1,2,-2],![0,1,3,-2],![0,1,3,-1],![0,1,4,-2],![0,2,-1,-3],![0,2,-1,0],![0,2,-1,2],![0,2,-1,3],![0,2,0,-3],![0,2,0,-1],![0,2,1,-1],![0,2,2,-1],![0,2,4,-1],![0,2,5,-1],![0,3,0,-2],![0,3,0,-1],![0,3,1,-2],![0,4,1,-3],![0,5,2,-3],![0,5,3,-2],![1,-2,-3,0],![1,-2,-2,-3],![1,-2,-2,-2],![1,-2,-2,-1],![1,-2,-2,0],![1,-2,-2,1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-1,-3,0],![1,-1,-1,-3],![1,-1,-1,-1],![1,-1,-1,0],![1,-1,-1,2],![1,-1,1,0],![1,-1,2,0],![1,0,-3,0],![1,0,0,-3],![1,0,0,-2],![1,1,-2,0],![1,1,1,-2],![1,2,-1,0],![1,2,2,-1],![2,-4,-5,-3],![2,-4,-2,-3],![2,-3,-4,-2],![2,-3,-2,-3],![2,-3,-2,2],![2,-3,-1,-2],![2,-3,-1,3],![2,-2,-5,-3],![2,-2,-5,1],![2,-2,-4,1],![2,-2,-3,-3],![2,-2,-3,-2],![2,-2,-2,1],![2,-2,-1,1],![2,-2,0,-3],![2,-2,0,-1],![2,-2,0,1],![2,-2,0,3],![2,-2,1,-3],![2,-2,1,2],![2,-2,1,3],![2,-1,-3,-2],![2,-1,-3,0],![2,-1,-3,1],![2,-1,-2,0],![2,-1,-1,-3],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,-1,2],![2,-1,0,-2],![2,-1,0,-1],![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,2],![2,-1,1,3],![2,-1,2,-2],![2,-1,2,0],![2,-1,2,1],![2,0,-3,-1],![2,0,-3,0],![2,0,-2,-3],![2,0,-2,-1],![2,0,-1,0],![2,0,-1,1],![2,0,0,-3],![2,0,0,-1],![2,0,1,-1],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-2,2],![2,1,-2,3],![2,1,-1,-2],![2,1,-1,2],![2,1,-1,3],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,1,2,-2],![2,1,3,-2],![2,1,3,-1],![2,1,4,-2],![2,2,-1,-2],![2,2,0,-1],![2,2,2,-1],![2,3,0,-2],![2,3,0,-1],![2,3,1,-3],![2,3,1,-2],![2,3,2,-2],![2,4,1,-3],![2,4,1,-2],![2,5,2,-2],![2,5,3,-1],![2,6,4,-1],![2,7,4,-2],![3,0,-2,0],![3,0,-1,0],![3,0,0,-2],![3,0,0,-1],![3,1,-2,0],![3,1,-1,0],![3,1,1,-1],![3,2,-1,0],![3,2,2,-1],![4,-2,-4,-3],![4,-1,-4,-3],![4,-1,-4,2],![4,-1,-3,-2],![4,-1,-3,2],![4,-1,-2,-3],![4,-1,-2,2],![4,-1,-1,-3],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,-3],![4,-1,1,2],![4,-1,2,-3],![4,-1,2,2],![4,-1,2,3],![4,0,-2,-3],![4,0,-2,-1],![4,0,-1,1],![4,0,1,-1],![4,1,-2,-1],![4,1,-2,0],![4,1,-2,2],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,0],![4,1,-1,2],![4,1,0,-2],![4,1,0,-1],![4,1,1,-2],![4,1,1,-1],![4,1,3,-1],![4,2,-1,-3],![4,2,-1,0],![4,2,-1,2],![4,2,-1,3],![4,2,0,-3],![4,2,0,-1],![4,2,1,-1],![4,2,2,-1],![4,2,4,-1],![4,2,5,-1],![4,3,0,-2],![4,3,0,-1],![4,3,1,-3],![4,3,1,-2],![4,3,2,-2],![4,5,2,-3],![4,5,2,-2],![4,5,3,-2],![4,5,3,-1],![4,6,4,-1],![4,8,5,-1],![5,2,-1,0],![5,2,2,-1],![6,0,-2,-3],![6,1,-2,-3],![6,1,-2,-2],![6,1,-2,3],![6,1,-1,-2],![6,1,-1,3],![6,1,0,-3],![6,1,0,-2],![6,1,2,-2],![6,1,3,-2],![6,1,4,-2],![6,2,-1,-3],![6,2,-1,-2],![6,2,-1,3],![6,2,0,-3],![6,2,0,-1],![6,2,1,-1],![6,2,2,-1],![6,2,4,-1],![6,2,5,-1],![6,3,0,-2],![6,3,0,-1],![6,3,1,-2],![6,4,1,-3],![6,4,1,-2],![6,5,2,-3],![6,5,2,-2],![6,5,3,-2],![6,5,3,-1],![6,7,4,-2],![6,8,5,-1],![8,3,1,-3],![8,3,2,-2],![8,4,1,-3],![8,5,2,-2],![8,5,3,-1],![8,6,4,-1],![8,7,4,-2],![10,5,2,-3],![10,5,3,-2],![10,6,4,-1],![10,8,5,-1],![12,7,4,-2],![12,8,5,-1]]

def wires : List Source := [
.positive,.positive,.multiple 39 (-1),.multiple 54 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.negative,.negative,.negative,.negative,.negative,.negative,.negative,.negative,.multiple 82 1,.multiple 113 1,.multiple 143 1,.multiple 149 1,
.positive,.negative,.positive,.multiple 7 (-1),.positive,.multiple 3 (-1),.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 44 1,.multiple 44 1,.multiple 80 1,.multiple 102 1,.multiple 95 (-1),.negative,.multiple 49 (-1),.negative,.multiple 147 1,.multiple 147 1,.multiple 42 (-1),.negative,
.positive,.multiple 20 (-1),.positive,.multiple 50 1,.multiple 99 (-1),.negative,.multiple 173 1,.multiple 173 1,.multiple 43 (-1),.negative,.multiple 205 1,.multiple 205 1,
.positive,.positive,.positive,.positive,.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,
.multiple 35 1,.multiple 51 1,.multiple 82 1,.multiple 113 1,.negative,.negative,.multiple 91 (-1),.negative,.multiple 41 (-1),.multiple 56 (-1),.positive,.multiple 7 (-1),
.positive,.multiple 3 (-1),.positive,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 80 1,.multiple 102 1,
.multiple 142 1,.multiple 146 1,.multiple 177 1,.multiple 185 1,.multiple 42 (-1),.negative,.positive,.multiple 20 (-1),.positive,.multiple 50 1,.positive,.positive,
.multiple 99 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 46 1,.multiple 47 1,.multiple 85 1,.multiple 86 1,.negative,.multiple 206 (-1),
.negative,.multiple 182 (-1),.multiple 38 (-1),.multiple 38 (-1),.positive,.positive,.negative,.multiple 148 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 14 (-1),.negative,.multiple 26 (-1),.multiple 84 1,.multiple 87 1,.negative,.multiple 181 (-1),
.negative,.multiple 144 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 122 (-1),.negative,.multiple 53 (-1),.positive,.positive,
.negative,.multiple 55 (-1),.negative,.multiple 13 (-1),.multiple 45 1,.multiple 48 1,.negative,.multiple 107 (-1),.positive,.positive,.negative,.multiple 52 (-1),
.positive,.positive,.negative,.negative,.multiple 46 1,.multiple 47 1,.multiple 37 1,.multiple 39 1,.multiple 85 1,.multiple 86 1,.negative,.multiple 182 (-1),
.negative,.multiple 145 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 150 (-1),.negative,.multiple 130 (-1),.negative,.multiple 57 (-1),
.negative,.multiple 14 (-1),.negative,.multiple 26 (-1),.multiple 36 1,.multiple 40 1,.multiple 84 1,.multiple 87 1,.negative,.multiple 181 (-1),.negative,.multiple 144 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 55 (-1),.negative,.multiple 13 (-1),.multiple 45 1,.multiple 48 1,
.multiple 83 1,.multiple 88 1,.negative,.multiple 107 (-1),.negative,.positive,.negative,.multiple 20 1,.multiple 14 1,.positive,.multiple 26 1,.positive,
.negative,.multiple 28 (-1),.negative,.multiple 27 (-1),.multiple 25 (-1),.multiple 25 (-1),.multiple 11 (-1),.multiple 24 (-1),.negative,.multiple 17 (-1),.multiple 12 (-1),.multiple 12 (-1),
.positive,.multiple 2 (-1),.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 15 1,.positive,
.negative,.multiple 18 (-1),.negative,.multiple 16 (-1),.multiple 6 (-1),.multiple 6 (-1),.positive,.multiple 1 (-1),.negative,.multiple 4 1,.negative,.multiple 8 1,
.positive,.positive,.negative,.multiple 21 1,.negative,.positive,.multiple 9 (-1),.positive,.negative,.multiple 5 1,.positive,.positive,
.negative,.multiple 22 1,.positive,.positive,.negative,.positive,.negative,.multiple 20 1,.multiple 87 (-1),.positive,.multiple 70 (-1),.positive,
.negative,.multiple 66 1,.negative,.multiple 67 1,.multiple 71 1,.multiple 71 1,.multiple 161 1,.multiple 74 1,.negative,.multiple 81 1,.multiple 92 1,.multiple 92 1,
.positive,.multiple 100 1,.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 157 (-1),.positive,
.negative,.multiple 153 1,.negative,.multiple 155 1,.multiple 164 1,.multiple 164 1,.positive,.multiple 166 1,.negative,.multiple 174 1,.negative,.multiple 178 1,
.positive,.positive,.negative,.multiple 186 1,.negative,.positive,.multiple 212 (-1),.positive,.negative,.multiple 210 1,.positive,.positive,
.negative,.multiple 220 1,.positive,.positive,.multiple 108 1,.positive,.multiple 158 1,.multiple 185 1,.multiple 182 1,.positive,.multiple 224 1,.positive,
.negative,.multiple 226 (-1),.negative,.multiple 225 (-1),.multiple 223 (-1),.multiple 223 (-1),.multiple 214 (-1),.multiple 222 (-1),.negative,.multiple 183 (-1),.multiple 180 (-1),.multiple 180 (-1),
.multiple 156 (-1),.multiple 172 (-1),.multiple 68 (-1),.multiple 101 (-1),.negative,.positive,.multiple 89 1,.positive,.multiple 159 1,.positive,.multiple 215 1,.positive,
.negative,.multiple 217 (-1),.negative,.multiple 216 (-1),.multiple 211 (-1),.multiple 211 (-1),.multiple 207 (-1),.multiple 209 (-1),.negative,.multiple 98 (-1),.negative,.multiple 94 (-1),
.multiple 79 (-1),.multiple 79 (-1),.negative,.multiple 21 1,.multiple 72 1,.positive,.multiple 163 1,.positive,.negative,.multiple 165 (-1),.multiple 152 (-1),.multiple 152 (-1),
.negative,.multiple 76 (-1),.multiple 65 (-1),.multiple 65 (-1),.negative,.positive,.negative,.multiple 185 1,.multiple 123 1,.positive,.multiple 191 1,.positive,
.negative,.multiple 193 (-1),.negative,.multiple 192 (-1),.multiple 190 (-1),.multiple 190 (-1),.multiple 120 (-1),.multiple 189 (-1),.negative,.multiple 126 (-1),.multiple 121 (-1),.multiple 121 (-1),
.positive,.multiple 112 (-1),.positive,.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 124 1,.positive,
.negative,.multiple 127 (-1),.negative,.multiple 125 (-1),.multiple 116 (-1),.multiple 116 (-1),.positive,.multiple 111 (-1),.negative,.multiple 114 1,.negative,.multiple 117 1,
.positive,.positive,.negative,.multiple 186 1,.negative,.positive,.multiple 118 (-1),.positive,.negative,.multiple 115 1,.positive,.positive,
.negative,.multiple 187 1,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 14 1,.multiple 105 (-1),.multiple 26 1,.multiple 82 (-1),
.multiple 58 1,.multiple 237 (-1),.multiple 60 1,.multiple 203 (-1),.multiple 106 1,.multiple 106 1,.positive,.positive,.multiple 69 1,.multiple 202 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 121 1,.multiple 121 (-1),.multiple 120 1,.multiple 189 (-1),.multiple 119 1,.multiple 228 (-1),.multiple 135 1,.multiple 169 (-1),
.multiple 151 1,.multiple 236 (-1),.multiple 154 1,.multiple 201 (-1),.positive,.positive,.positive,.positive,.multiple 168 1,.multiple 233 (-1),.multiple 176 1,.multiple 197 (-1),
.positive,.positive,.multiple 175 1,.multiple 231 (-1),.multiple 188 1,.multiple 227 (-1),.multiple 196 1,.multiple 219 (-1),.multiple 208 1,.multiple 232 (-1),.positive,.positive,
.multiple 218 1,.multiple 230 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 87 (-1),.multiple 105 (-1),.multiple 70 (-1),.multiple 82 (-1),
.negative,.multiple 204 (-1),.negative,.multiple 140 (-1),.multiple 170 1,.multiple 170 1,.positive,.positive,.negative,.multiple 139 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 12 1,.multiple 12 (-1),.multiple 93 (-1),.multiple 129 (-1),.multiple 162 (-1),.multiple 195 (-1),.multiple 62 (-1),.multiple 104 (-1),
.negative,.multiple 141 (-1),.negative,.multiple 34 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 138 (-1),.multiple 6 1,.multiple 31 (-1),
.positive,.positive,.multiple 97 (-1),.multiple 137 (-1),.multiple 75 (-1),.multiple 131 (-1),.multiple 64 (-1),.multiple 128 (-1),.multiple 0 1,.multiple 33 (-1),.positive,.positive,
.multiple 19 1,.multiple 32 (-1),.positive,.positive,.multiple 108 1,.negative,.multiple 158 1,.negative,.multiple 182 1,.positive,.multiple 224 1,.positive,
.negative,.multiple 250 (-1),.negative,.multiple 247 (-1),.multiple 171 (-1),.multiple 171 (-1),.multiple 160 (-1),.multiple 73 (-1),.negative,.multiple 242 (-1),.multiple 90 (-1),.multiple 90 (-1),
.multiple 61 (-1),.positive,.positive,.positive,.multiple 121 1,.multiple 121 (-1),.multiple 179 1,.multiple 129 (-1),.multiple 213 1,.multiple 132 (-1),.multiple 239 1,.positive,
.negative,.multiple 249 (-1),.negative,.multiple 246 (-1),.multiple 63 (-1),.multiple 63 (-1),.multiple 59 (-1),.positive,.multiple 103 1,.multiple 241 (-1),.multiple 116 1,.multiple 229 (-1),
.positive,.positive,.multiple 175 1,.multiple 231 (-1),.multiple 221 1,.multiple 194 (-1),.multiple 238 1,.multiple 128 (-1),.multiple 110 1,.multiple 245 (-1),.positive,.positive,
.multiple 184 1,.multiple 240 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 123 1,.positive,.multiple 191 1,.positive,
.negative,.multiple 248 (-1),.negative,.multiple 243 (-1),.multiple 109 (-1),.multiple 109 (-1),.positive,.positive,.negative,.multiple 235 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 12 1,.multiple 12 (-1),.multiple 11 1,.multiple 24 (-1),.multiple 10 1,.multiple 30 (-1),.multiple 198 1,.positive,
.negative,.multiple 244 (-1),.negative,.multiple 234 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 200 (-1),.multiple 96 (-1),.multiple 134 (-1),
.positive,.positive,.multiple 97 (-1),.multiple 137 (-1),.multiple 23 1,.multiple 29 (-1),.multiple 133 1,.multiple 77 1,.multiple 167 (-1),.multiple 199 (-1),.positive,.positive,
.multiple 78 (-1),.multiple 136 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_8_0.linear,PascalFifth_8_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 8) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_8_0.nonnegative x hx

#print axioms control

end PascalWiring_8_0
