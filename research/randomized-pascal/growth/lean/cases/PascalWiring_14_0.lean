import PascalFifth_14_0

import PascalOneFifth

namespace PascalWiring_14_0

open PascalForms PascalOneFifth

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def basis : Array PascalCone.IVec := #[![0,1,-5,-2],![0,1,-4,-2],![0,1,-4,-1],![0,1,-3,-2],![0,1,-2,-3],![0,1,-2,-2],![0,1,-2,-1],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,2],![0,1,0,-3],![0,1,0,-2],![0,1,0,-1],![0,1,1,-2],![0,1,1,-1],![0,2,-3,-1],![0,2,-3,0],![0,2,-2,-1],![0,2,-1,-3],![0,2,-1,-1],![0,2,-1,0],![0,2,-1,1],![0,2,-1,2],![0,2,0,-3],![0,2,1,-1],![0,2,2,-1],![0,3,-2,1],![0,3,-1,0],![0,3,-1,2],![0,3,0,-2],![0,3,1,-2],![0,3,2,-1],![0,4,-1,1],![0,4,-1,2],![0,4,0,-3],![0,5,0,-3],![0,5,0,-2],![1,-2,-3,-3],![1,-2,-3,0],![1,-2,-2,-2],![1,-2,-2,0],![1,-2,-1,-1],![1,-2,-1,0],![1,-2,0,0],![1,-2,1,0],![1,-2,1,1],![1,-1,-3,-3],![1,-1,-3,0],![1,-1,-2,0],![1,-1,-1,-1],![1,-1,0,0],![1,-1,2,0],![1,-1,2,2],![1,0,-3,-3],![1,0,-3,0],![1,0,-2,-2],![1,1,-2,-2],![1,1,-2,0],![1,1,-1,0],![1,2,-1,-1],![1,2,-1,0],![2,-4,-5,-3],![2,-4,-2,-3],![2,-3,-4,-3],![2,-3,-4,-2],![2,-3,-1,-2],![2,-3,1,2],![2,-3,1,3],![2,-2,-6,-3],![2,-2,-4,-3],![2,-2,-3,-1],![2,-2,-2,1],![2,-2,-1,-3],![2,-2,-1,-2],![2,-2,-1,1],![2,-2,-1,2],![2,-2,0,-3],![2,-2,0,3],![2,-2,1,1],![2,-2,1,3],![2,-2,2,1],![2,-2,3,1],![2,-1,-4,-2],![2,-1,-3,-3],![2,-1,-3,0],![2,-1,-2,-2],![2,-1,-2,-1],![2,-1,-2,0],![2,-1,-1,-2],![2,-1,-1,-1],![2,-1,-1,0],![2,-1,-1,1],![2,-1,0,-2],![2,-1,0,0],![2,-1,0,2],![2,-1,1,-2],![2,-1,1,0],![2,-1,1,1],![2,-1,1,2],![2,-1,1,3],![2,-1,2,0],![2,-1,2,1],![2,-1,2,2],![2,-1,4,1],![2,0,-4,-1],![2,0,-3,-3],![2,0,-3,0],![2,0,-2,-1],![2,0,-1,-3],![2,0,-1,-1],![2,0,-1,0],![2,0,-1,1],![2,0,1,-1],![2,1,-5,-2],![2,1,-4,-2],![2,1,-4,-1],![2,1,-3,-2],![2,1,-2,-3],![2,1,-2,-2],![2,1,-2,-1],![2,1,-2,0],![2,1,-1,-2],![2,1,-1,-1],![2,1,-1,0],![2,1,-1,2],![2,1,0,-3],![2,1,0,-2],![2,1,0,-1],![2,1,1,-2],![2,1,1,-1],![2,2,-1,-1],![2,2,-1,0],![2,2,-1,1],![2,2,1,-2],![2,2,1,-1],![2,3,-2,1],![2,3,-1,-3],![2,3,-1,-2],![2,3,-1,2],![2,3,0,-2],![2,3,1,-2],![2,3,2,-1],![2,4,-1,1],![2,4,0,-3],![2,4,1,-2],![2,5,1,-2],![2,5,1,-1],![2,6,1,-1],![2,7,1,-2],![3,0,-2,-2],![3,0,-1,-1],![3,0,-1,0],![3,1,-2,0],![3,1,-1,-1],![3,1,-1,0],![3,2,-1,-1],![3,2,-1,0],![4,-2,-1,-3],![4,-1,-6,-3],![4,-1,-4,-3],![4,-1,-3,-3],![4,-1,-3,-2],![4,-1,-2,-3],![4,-1,-1,-3],![4,-1,-1,2],![4,-1,0,-3],![4,-1,0,-2],![4,-1,0,2],![4,-1,0,3],![4,-1,1,2],![4,-1,2,3],![4,-1,3,2],![4,-1,4,2],![4,-1,5,2],![4,0,-2,-1],![4,0,-1,-3],![4,0,-1,1],![4,0,1,-1],![4,1,-4,-1],![4,1,-2,-2],![4,1,-2,-1],![4,1,-2,0],![4,1,-1,-3],![4,1,-1,-2],![4,1,-1,-1],![4,1,-1,0],![4,1,-1,2],![4,1,0,-2],![4,1,1,-1],![4,2,-3,-1],![4,2,-3,0],![4,2,-2,-1],![4,2,-1,-3],![4,2,-1,-1],![4,2,-1,0],![4,2,-1,1],![4,2,-1,2],![4,2,0,-3],![4,2,1,-1],![4,2,2,-1],![4,3,-2,1],![4,3,-1,-3],![4,3,-1,-2],![4,3,-1,2],![4,3,0,-2],![4,3,1,-2],![4,3,2,-1],![4,4,-1,2],![4,5,0,-3],![4,5,0,-2],![4,5,1,-2],![4,5,1,-1],![4,6,1,-1],![4,8,2,-1],![5,2,-1,-1],![5,2,-1,0],![6,0,-5,-3],![6,1,-5,-2],![6,1,-4,-2],![6,1,-3,-2],![6,1,-2,-3],![6,1,-1,-2],![6,1,0,-3],![6,1,0,-2],![6,1,1,-2],![6,2,-3,-1],![6,2,-2,-1],![6,2,-1,-3],![6,2,-1,-1],![6,2,0,-3],![6,2,1,-2],![6,2,1,-1],![6,2,2,-1],![6,3,-2,1],![6,3,-1,0],![6,3,-1,2],![6,3,0,-2],![6,3,1,-2],![6,3,2,-1],![6,4,-1,1],![6,4,0,-3],![6,4,1,-2],![6,5,0,-3],![6,5,0,-2],![6,5,1,-2],![6,5,1,-1],![6,7,1,-2],![6,8,2,-1],![8,3,-1,-3],![8,3,-1,-2],![8,4,-1,1],![8,4,-1,2],![8,4,0,-3],![8,5,1,-2],![8,5,1,-1],![8,6,1,-1],![8,7,1,-2],![10,5,0,-3],![10,5,0,-2],![10,6,1,-1],![10,8,2,-1],![12,7,1,-2],![12,8,2,-1]]

def wires : List Source := [
.positive,.negative,.multiple 45 (-1),.negative,.positive,.multiple 60 1,.positive,.multiple 133 1,.multiple 217 (-1),.negative,.multiple 196 (-1),.negative,
.multiple 62 (-1),.multiple 62 (-1),.multiple 22 (-1),.multiple 7 (-1),.multiple 156 (-1),.negative,.multiple 10 (-1),.multiple 10 (-1),.multiple 98 1,.positive,.positive,.positive,
.positive,.negative,.positive,.negative,.positive,.negative,.positive,.multiple 122 1,.multiple 183 (-1),.negative,.multiple 154 (-1),.negative,
.multiple 53 1,.multiple 53 1,.multiple 102 1,.positive,.multiple 89 (-1),.negative,.multiple 50 (-1),.negative,.positive,.positive,.multiple 42 (-1),.negative,
.positive,.negative,.positive,.multiple 49 1,.multiple 86 (-1),.negative,.positive,.positive,.multiple 40 (-1),.negative,.positive,.positive,
.positive,.negative,.positive,.multiple 60 1,.positive,.multiple 59 1,.positive,.multiple 133 1,.multiple 196 (-1),.negative,.multiple 158 (-1),.negative,
.multiple 46 1,.positive,.multiple 98 1,.positive,.multiple 153 (-1),.negative,.multiple 92 (-1),.negative,.multiple 44 (-1),.negative,.positive,.negative,
.positive,.negative,.positive,.multiple 56 1,.positive,.multiple 122 1,.multiple 183 (-1),.negative,.multiple 154 (-1),.negative,.multiple 102 1,.positive,
.positive,.positive,.positive,.positive,.multiple 42 (-1),.negative,.positive,.negative,.positive,.multiple 49 1,.positive,.multiple 108 1,
.multiple 86 (-1),.negative,.negative,.negative,.negative,.negative,.multiple 51 1,.multiple 52 1,.multiple 91 1,.multiple 95 1,.negative,.multiple 216 (-1),
.negative,.multiple 186 (-1),.multiple 43 (-1),.multiple 43 (-1),.positive,.positive,.negative,.multiple 155 (-1),.positive,.positive,.positive,.positive,
.positive,.positive,.negative,.positive,.negative,.multiple 9 (-1),.negative,.multiple 21 (-1),.multiple 87 1,.multiple 99 1,.negative,.multiple 181 (-1),
.negative,.multiple 151 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 120 (-1),.negative,.multiple 57 (-1),.positive,.positive,
.negative,.multiple 58 (-1),.negative,.multiple 5 (-1),.multiple 48 1,.multiple 54 1,.negative,.multiple 107 (-1),.positive,.positive,.negative,.multiple 55 (-1),
.positive,.positive,.negative,.negative,.multiple 51 1,.multiple 52 1,.multiple 41 1,.multiple 45 1,.multiple 91 1,.multiple 95 1,.negative,.multiple 186 (-1),
.negative,.multiple 152 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 157 (-1),.negative,.multiple 132 (-1),.negative,.multiple 61 (-1),
.negative,.multiple 9 (-1),.negative,.multiple 21 (-1),.multiple 39 1,.multiple 47 1,.multiple 87 1,.multiple 99 1,.negative,.multiple 181 (-1),.negative,.multiple 151 (-1),
.positive,.positive,.positive,.positive,.positive,.positive,.negative,.multiple 58 (-1),.negative,.multiple 5 (-1),.multiple 48 1,.multiple 54 1,
.multiple 85 1,.multiple 104 1,.negative,.multiple 107 (-1),.negative,.multiple 10 1,.negative,.multiple 18 1,.multiple 9 1,.multiple 22 1,.multiple 21 1,.multiple 29 1,
.negative,.multiple 27 (-1),.negative,.multiple 26 (-1),.multiple 19 (-1),.multiple 19 (-1),.multiple 3 (-1),.multiple 17 (-1),.negative,.multiple 16 (-1),.multiple 6 (-1),.multiple 6 (-1),
.positive,.multiple 2 (-1),.positive,.positive,.negative,.positive,.negative,.multiple 23 1,.negative,.multiple 28 1,.multiple 8 1,.multiple 34 1,
.negative,.multiple 15 (-1),.negative,.multiple 13 (-1),.multiple 1 (-1),.multiple 1 (-1),.positive,.multiple 0 (-1),.negative,.multiple 11 1,.negative,.positive,
.positive,.positive,.negative,.multiple 24 1,.negative,.multiple 30 1,.negative,.multiple 35 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.negative,.multiple 10 1,.negative,.multiple 18 1,.multiple 99 (-1),.multiple 22 1,.multiple 80 (-1),.multiple 29 1,
.negative,.multiple 73 1,.negative,.multiple 76 1,.multiple 82 1,.multiple 82 1,.multiple 173 1,.multiple 83 1,.negative,.multiple 93 1,.multiple 103 1,.multiple 103 1,
.positive,.multiple 105 1,.positive,.positive,.negative,.positive,.negative,.multiple 134 1,.negative,.multiple 137 1,.multiple 171 (-1),.multiple 144 1,
.negative,.multiple 166 1,.negative,.multiple 169 1,.multiple 174 1,.multiple 174 1,.positive,.multiple 175 1,.negative,.multiple 188 1,.negative,.positive,
.positive,.positive,.negative,.multiple 198 1,.negative,.multiple 205 1,.negative,.multiple 209 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.multiple 111 1,.multiple 125 1,.multiple 162 1,.multiple 192 1,.multiple 186 1,.multiple 196 1,.multiple 230 1,.multiple 236 1,
.negative,.multiple 234 (-1),.negative,.multiple 233 (-1),.multiple 228 (-1),.multiple 228 (-1),.multiple 221 (-1),.multiple 227 (-1),.negative,.multiple 190 (-1),.multiple 182 (-1),.multiple 182 (-1),
.multiple 161 (-1),.multiple 180 (-1),.multiple 71 (-1),.multiple 106 (-1),.negative,.positive,.multiple 90 1,.multiple 134 1,.multiple 164 1,.multiple 202 1,.multiple 223 1,.multiple 241 1,
.negative,.multiple 226 (-1),.negative,.multiple 225 (-1),.multiple 220 (-1),.multiple 220 (-1),.multiple 218 (-1),.multiple 219 (-1),.negative,.multiple 97 (-1),.negative,.multiple 94 (-1),
.multiple 84 (-1),.multiple 84 (-1),.negative,.multiple 24 1,.multiple 74 1,.multiple 140 1,.multiple 165 1,.multiple 209 1,.negative,.multiple 167 (-1),.multiple 160 (-1),.multiple 160 (-1),
.negative,.multiple 78 (-1),.multiple 70 (-1),.multiple 70 (-1),.negative,.multiple 125 1,.negative,.multiple 192 1,.multiple 124 1,.multiple 196 1,.multiple 195 1,.multiple 236 1,
.negative,.multiple 201 (-1),.negative,.multiple 200 (-1),.multiple 193 (-1),.multiple 193 (-1),.multiple 118 (-1),.multiple 191 (-1),.negative,.multiple 131 (-1),.multiple 121 (-1),.multiple 121 (-1),
.positive,.multiple 117 (-1),.positive,.positive,.negative,.positive,.negative,.multiple 197 1,.negative,.multiple 235 1,.multiple 123 1,.multiple 252 1,
.negative,.multiple 130 (-1),.negative,.multiple 128 (-1),.multiple 116 (-1),.multiple 116 (-1),.positive,.multiple 115 (-1),.negative,.multiple 126 1,.negative,.positive,
.positive,.positive,.negative,.multiple 198 1,.negative,.multiple 237 1,.negative,.multiple 253 1,.negative,.positive,.positive,.positive,
.negative,.positive,.positive,.positive,.negative,.negative,.negative,.negative,.multiple 9 1,.negative,.multiple 21 1,.multiple 98 (-1),
.multiple 64 1,.multiple 249 (-1),.multiple 67 1,.multiple 214 (-1),.positive,.positive,.positive,.positive,.multiple 75 1,.multiple 213 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 129 1,.multiple 129 (-1),.multiple 123 1,.multiple 200 (-1),.multiple 119 1,.multiple 240 (-1),.multiple 139 1,.multiple 179 (-1),
.multiple 159 1,.multiple 248 (-1),.multiple 168 1,.multiple 211 (-1),.positive,.positive,.positive,.positive,.multiple 177 1,.multiple 246 (-1),.multiple 189 1,.multiple 206 (-1),
.positive,.positive,.multiple 184 1,.multiple 243 (-1),.multiple 194 1,.multiple 239 (-1),.multiple 203 1,.multiple 232 (-1),.multiple 224 1,.multiple 244 (-1),.positive,.positive,
.multiple 231 1,.multiple 242 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 99 (-1),.negative,.multiple 80 (-1),.multiple 98 (-1),
.negative,.multiple 215 (-1),.negative,.multiple 149 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 148 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 14 1,.multiple 14 (-1),.multiple 100 (-1),.multiple 136 (-1),.multiple 172 (-1),.multiple 208 (-1),.multiple 68 (-1),.multiple 114 (-1),
.negative,.multiple 150 (-1),.negative,.multiple 38 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 147 (-1),.multiple 13 1,.multiple 31 (-1),
.positive,.positive,.multiple 101 (-1),.multiple 146 (-1),.multiple 81 (-1),.multiple 142 (-1),.multiple 69 (-1),.multiple 135 (-1),.multiple 12 1,.multiple 37 (-1),.positive,.positive,
.multiple 25 1,.multiple 36 (-1),.positive,.positive,.multiple 111 1,.negative,.multiple 162 1,.negative,.multiple 186 1,.multiple 112 1,.multiple 230 1,.multiple 187 1,
.negative,.multiple 264 (-1),.negative,.multiple 261 (-1),.multiple 176 (-1),.multiple 176 (-1),.multiple 163 (-1),.multiple 72 (-1),.negative,.multiple 256 (-1),.multiple 88 (-1),.multiple 88 (-1),
.multiple 65 (-1),.positive,.positive,.positive,.multiple 129 1,.multiple 129 (-1),.multiple 185 1,.multiple 136 (-1),.multiple 222 1,.multiple 143 (-1),.multiple 251 1,.multiple 113 1,
.negative,.multiple 263 (-1),.negative,.multiple 260 (-1),.multiple 66 (-1),.multiple 66 (-1),.multiple 63 (-1),.positive,.multiple 110 1,.multiple 255 (-1),.multiple 128 1,.multiple 238 (-1),
.positive,.positive,.multiple 184 1,.multiple 243 (-1),.multiple 229 1,.multiple 207 (-1),.multiple 250 1,.multiple 135 (-1),.multiple 127 1,.multiple 259 (-1),.positive,.positive,
.multiple 199 1,.multiple 254 (-1),.positive,.positive,.negative,.negative,.negative,.negative,.multiple 124 1,.multiple 112 1,.multiple 195 1,.multiple 187 1,
.negative,.multiple 262 (-1),.negative,.multiple 257 (-1),.multiple 109 (-1),.multiple 109 (-1),.positive,.positive,.negative,.multiple 247 (-1),.positive,.positive,
.positive,.positive,.positive,.positive,.multiple 14 1,.multiple 14 (-1),.multiple 8 1,.multiple 26 (-1),.multiple 4 1,.multiple 33 (-1),.multiple 204 1,.multiple 178 1,
.negative,.multiple 258 (-1),.negative,.multiple 245 (-1),.positive,.positive,.positive,.positive,.negative,.multiple 212 (-1),.multiple 96 (-1),.multiple 141 (-1),
.positive,.positive,.multiple 101 (-1),.multiple 146 (-1),.multiple 20 1,.multiple 32 (-1),.multiple 138 1,.multiple 77 1,.multiple 170 (-1),.multiple 210 (-1),.positive,.positive,
.multiple 79 (-1),.multiple 145 (-1),.positive,.positive]

def target : Form := ⟨PascalFifth_14_0.linear,PascalFifth_14_0.fs⟩

theorem correct : compresses (raw (PascalData.ranks 14) 0) target basis wires = true := by decide +kernel

theorem control (x : PascalCone.RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalFifth_14_0.nonnegative x hx

#print axioms control

end PascalWiring_14_0
