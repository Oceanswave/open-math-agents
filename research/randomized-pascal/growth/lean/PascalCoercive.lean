import PascalOneFifth
import PascalPotentialBounds

namespace PascalCoercive
open PascalOneFifth PascalPotentialBounds

/-- Each pair selects two supporting lines for a positive absolute-value feature. -/
def slopes : List (ℤ × ℤ) := [
  (0,0),
  (0,0),
  (101,101),
  (0,0),
  (2551,2551),
  (-23719,-23719),
  (-493,-493),
  (0,0),
  (-10275,-10275),
  (-22273,33787),
  (0,0),
  (-2801,-2801),
  (-16898,-16898),
  (9149,9149),
  (0,0),
  (4069,4069),
  (0,0),
  (-14015,14015),
  (0,0),
  (-3817,-3817),
  (-8627,-8627),
  (0,0),
  (14877,14877),
  (-4929,-4929),
  (-9989,-9989),
  (6133,6133),
  (3376,3376),
  (0,0),
  (-2118,-2118),
  (-998,-998),
  (888,888),
  (0,0),
  (-1526,-1526),
  (-14960,-14960),
  (520,520),
  (0,0),
  (-9832,-9832),
  (2489,2489),
  (-1047,-1047),
  (3597,3597)]

/-- The local observable controls the total of the three parents from below. -/
theorem coercive (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    53034*(x+y+z) ≤ observable false x y z := by
  let l := features.zip slopes
  have valid : ∀ i ∈ l, good i := by decide +kernel
  have computed : total l = (48144,53034,48144) := by decide +kernel
  have h := lower l valid x y z hx hy hz
  rw [computed] at h
  change 53034*(x+y+z) ≤ 4890*(x+z)+(l.map fun i => term i x y z).sum
  norm_num only [Int.cast_ofNat] at h
  linarith only [h]

#print axioms coercive
end PascalCoercive
