import Direct306x0
import Direct306x4
import Direct306x8
import Direct306x12
import Direct306x16
import Direct306x20
import Direct306x24
import Direct306x28
import Direct306x32
import Direct306x36
import Direct306x40
import Direct306x44
import Direct306x48
import Direct306x52
import Direct306x56
import Direct306x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks306 : r306.triple.rs=part306x0 ++ part306x1 ++ part306x2 ++ part306x3 ++ part306x4 ++ part306x5 ++ part306x6 ++ part306x7 ++ part306x8 ++ part306x9 ++ part306x10 ++ part306x11 ++ part306x12 ++ part306x13 ++ part306x14 ++ part306x15 ++ part306x16 ++ part306x17 ++ part306x18 ++ part306x19 ++ part306x20 ++ part306x21 ++ part306x22 ++ part306x23 ++ part306x24 ++ part306x25 ++ part306x26 ++ part306x27 ++ part306x28 ++ part306x29 ++ part306x30 ++ part306x31 ++ part306x32 ++ part306x33 ++ part306x34 ++ part306x35 ++ part306x36 ++ part306x37 ++ part306x38 ++ part306x39 ++ part306x40 ++ part306x41 ++ part306x42 ++ part306x43 ++ part306x44 ++ part306x45 ++ part306x46 ++ part306x47 ++ part306x48 ++ part306x49 ++ part306x50 ++ part306x51 ++ part306x52 ++ part306x53 ++ part306x54 ++ part306x55 ++ part306x56 ++ part306x57 ++ part306x58 ++ part306x59 ++ part306x60 ++ part306x61 ++ part306x62 ++ part306x63 := by decide +kernel
private theorem pass306 : Sieve.Direct.test r306=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r306.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)))=true
  rw [blocks306]
  simp only [List.any_append,ok306x0,ok306x1,ok306x2,ok306x3,ok306x4,ok306x5,ok306x6,ok306x7,ok306x8,ok306x9,ok306x10,ok306x11,ok306x12,ok306x13,ok306x14,ok306x15,ok306x16,ok306x17,ok306x18,ok306x19,ok306x20,ok306x21,ok306x22,ok306x23,ok306x24,ok306x25,ok306x26,ok306x27,ok306x28,ok306x29,ok306x30,ok306x31,ok306x32,ok306x33,ok306x34,ok306x35,ok306x36,ok306x37,ok306x38,ok306x39,ok306x40,ok306x41,ok306x42,ok306x43,ok306x44,ok306x45,ok306x46,ok306x47,ok306x48,ok306x49,ok306x50,ok306x51,ok306x52,ok306x53,ok306x54,ok306x55,ok306x56,ok306x57,ok306x58,ok306x59,ok306x60,ok306x61,ok306x62,ok306x63,Bool.or_self,Bool.not_false]
def rows306 : List Row := [r306]
theorem all306 : ∀ d ∈ rows306.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows306,pass306])
end PowerfulEuclid.Cube
