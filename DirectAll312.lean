import Direct312x0
import Direct312x4
import Direct312x8
import Direct312x12
import Direct312x16
import Direct312x20
import Direct312x24
import Direct312x28
import Direct312x32
import Direct312x36
import Direct312x40
import Direct312x44
import Direct312x48
import Direct312x52
import Direct312x56
import Direct312x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks312 : r312.triple.rs=part312x0 ++ part312x1 ++ part312x2 ++ part312x3 ++ part312x4 ++ part312x5 ++ part312x6 ++ part312x7 ++ part312x8 ++ part312x9 ++ part312x10 ++ part312x11 ++ part312x12 ++ part312x13 ++ part312x14 ++ part312x15 ++ part312x16 ++ part312x17 ++ part312x18 ++ part312x19 ++ part312x20 ++ part312x21 ++ part312x22 ++ part312x23 ++ part312x24 ++ part312x25 ++ part312x26 ++ part312x27 ++ part312x28 ++ part312x29 ++ part312x30 ++ part312x31 ++ part312x32 ++ part312x33 ++ part312x34 ++ part312x35 ++ part312x36 ++ part312x37 ++ part312x38 ++ part312x39 ++ part312x40 ++ part312x41 ++ part312x42 ++ part312x43 ++ part312x44 ++ part312x45 ++ part312x46 ++ part312x47 ++ part312x48 ++ part312x49 ++ part312x50 ++ part312x51 ++ part312x52 ++ part312x53 ++ part312x54 ++ part312x55 ++ part312x56 ++ part312x57 ++ part312x58 ++ part312x59 ++ part312x60 ++ part312x61 ++ part312x62 ++ part312x63 := by decide +kernel
private theorem pass312 : Sieve.Direct.test r312=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r312.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)))=true
  rw [blocks312]
  simp only [List.any_append,ok312x0,ok312x1,ok312x2,ok312x3,ok312x4,ok312x5,ok312x6,ok312x7,ok312x8,ok312x9,ok312x10,ok312x11,ok312x12,ok312x13,ok312x14,ok312x15,ok312x16,ok312x17,ok312x18,ok312x19,ok312x20,ok312x21,ok312x22,ok312x23,ok312x24,ok312x25,ok312x26,ok312x27,ok312x28,ok312x29,ok312x30,ok312x31,ok312x32,ok312x33,ok312x34,ok312x35,ok312x36,ok312x37,ok312x38,ok312x39,ok312x40,ok312x41,ok312x42,ok312x43,ok312x44,ok312x45,ok312x46,ok312x47,ok312x48,ok312x49,ok312x50,ok312x51,ok312x52,ok312x53,ok312x54,ok312x55,ok312x56,ok312x57,ok312x58,ok312x59,ok312x60,ok312x61,ok312x62,ok312x63,Bool.or_self,Bool.not_false]
def rows312 : List Row := [r312]
theorem all312 : ∀ d ∈ rows312.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows312,pass312])
end PowerfulEuclid.Cube
