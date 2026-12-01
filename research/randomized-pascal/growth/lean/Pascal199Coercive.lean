import Pascal199Observable
import PascalPotentialBounds

namespace Pascal199Coercive
open Pascal199Observable PascalPotentialBounds

/-- Each pair selects two supporting lines for a positive absolute-value feature. -/
def slopes : List (ℤ × ℤ) := [
  (0,0),
  (0,0),
  (0,0),
  (4632,4632),
  (0,0),
  (1338,1338),
  (-20524,-20524),
  (0,0),
  (-5216,-5216),
  (-9171,-9171),
  (-28907,33569),
  (0,0),
  (-17494,-17494),
  (0,0),
  (8588,8588),
  (0,0),
  (-3674,-3674),
  (3503,3503),
  (-565,-565),
  (0,0),
  (-15619,15619),
  (0,0),
  (-2344,-2344),
  (-15213,-15213),
  (0,0),
  (0,0),
  (15019,15019),
  (-2515,-2515),
  (-10918,-10918),
  (5270,5270),
  (3369,3369),
  (-1286,-1286),
  (0,0),
  (-1787,-1787),
  (-4990,-4990),
  (1038,1038),
  (0,0),
  (-471,-471),
  (-13311,-13311),
  (0,0),
  (-7015,-7015),
  (2944,2944),
  (-667,-667),
  (2808,2808)]

/-- The local observable controls the total of the three parents from below. -/
theorem coercive (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    30000*(x+y+z) ≤ observable false x y z := by
  let l := features.zip slopes
  have valid : ∀ i ∈ l, good i := by decide +kernel
  have computed : total l = (7424,30186,7424) := by decide +kernel
  have h := lower l valid x y z hx hy hz
  rw [computed] at h
  change 30000*(x+y+z) ≤ 22758*(x+z)+(l.map fun i => term i x y z).sum
  norm_num only [Int.cast_ofNat] at h
  linarith only [h,hx,hy,hz]

#print axioms coercive
end Pascal199Coercive
