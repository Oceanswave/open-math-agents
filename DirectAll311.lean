import Direct311x0
import Direct311x4
import Direct311x8
import Direct311x12
import Direct311x16
import Direct311x20
import Direct311x24
import Direct311x28
import Direct311x32
import Direct311x36
import Direct311x40
import Direct311x44
import Direct311x48
import Direct311x52
import Direct311x56
import Direct311x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks311 : r311.triple.rs=part311x0 ++ part311x1 ++ part311x2 ++ part311x3 ++ part311x4 ++ part311x5 ++ part311x6 ++ part311x7 ++ part311x8 ++ part311x9 ++ part311x10 ++ part311x11 ++ part311x12 ++ part311x13 ++ part311x14 ++ part311x15 ++ part311x16 ++ part311x17 ++ part311x18 ++ part311x19 ++ part311x20 ++ part311x21 ++ part311x22 ++ part311x23 ++ part311x24 ++ part311x25 ++ part311x26 ++ part311x27 ++ part311x28 ++ part311x29 ++ part311x30 ++ part311x31 ++ part311x32 ++ part311x33 ++ part311x34 ++ part311x35 ++ part311x36 ++ part311x37 ++ part311x38 ++ part311x39 ++ part311x40 ++ part311x41 ++ part311x42 ++ part311x43 ++ part311x44 ++ part311x45 ++ part311x46 ++ part311x47 ++ part311x48 ++ part311x49 ++ part311x50 ++ part311x51 ++ part311x52 ++ part311x53 ++ part311x54 ++ part311x55 ++ part311x56 ++ part311x57 ++ part311x58 ++ part311x59 ++ part311x60 ++ part311x61 ++ part311x62 ++ part311x63 := by decide +kernel
private theorem pass311 : Sieve.Direct.test r311=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r311.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)))=true
  rw [blocks311]
  simp only [List.any_append,ok311x0,ok311x1,ok311x2,ok311x3,ok311x4,ok311x5,ok311x6,ok311x7,ok311x8,ok311x9,ok311x10,ok311x11,ok311x12,ok311x13,ok311x14,ok311x15,ok311x16,ok311x17,ok311x18,ok311x19,ok311x20,ok311x21,ok311x22,ok311x23,ok311x24,ok311x25,ok311x26,ok311x27,ok311x28,ok311x29,ok311x30,ok311x31,ok311x32,ok311x33,ok311x34,ok311x35,ok311x36,ok311x37,ok311x38,ok311x39,ok311x40,ok311x41,ok311x42,ok311x43,ok311x44,ok311x45,ok311x46,ok311x47,ok311x48,ok311x49,ok311x50,ok311x51,ok311x52,ok311x53,ok311x54,ok311x55,ok311x56,ok311x57,ok311x58,ok311x59,ok311x60,ok311x61,ok311x62,ok311x63,Bool.or_self,Bool.not_false]
def rows311 : List Row := [r311]
theorem all311 : ∀ d ∈ rows311.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows311,pass311])
end PowerfulEuclid.Cube
