import Direct309x0
import Direct309x4
import Direct309x8
import Direct309x12
import Direct309x16
import Direct309x20
import Direct309x24
import Direct309x28
import Direct309x32
import Direct309x36
import Direct309x40
import Direct309x44
import Direct309x48
import Direct309x52
import Direct309x56
import Direct309x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks309 : r309.triple.rs=part309x0 ++ part309x1 ++ part309x2 ++ part309x3 ++ part309x4 ++ part309x5 ++ part309x6 ++ part309x7 ++ part309x8 ++ part309x9 ++ part309x10 ++ part309x11 ++ part309x12 ++ part309x13 ++ part309x14 ++ part309x15 ++ part309x16 ++ part309x17 ++ part309x18 ++ part309x19 ++ part309x20 ++ part309x21 ++ part309x22 ++ part309x23 ++ part309x24 ++ part309x25 ++ part309x26 ++ part309x27 ++ part309x28 ++ part309x29 ++ part309x30 ++ part309x31 ++ part309x32 ++ part309x33 ++ part309x34 ++ part309x35 ++ part309x36 ++ part309x37 ++ part309x38 ++ part309x39 ++ part309x40 ++ part309x41 ++ part309x42 ++ part309x43 ++ part309x44 ++ part309x45 ++ part309x46 ++ part309x47 ++ part309x48 ++ part309x49 ++ part309x50 ++ part309x51 ++ part309x52 ++ part309x53 ++ part309x54 ++ part309x55 ++ part309x56 ++ part309x57 ++ part309x58 ++ part309x59 ++ part309x60 ++ part309x61 ++ part309x62 ++ part309x63 := by decide +kernel
private theorem pass309 : Sieve.Direct.test r309=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r309.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)))=true
  rw [blocks309]
  simp only [List.any_append,ok309x0,ok309x1,ok309x2,ok309x3,ok309x4,ok309x5,ok309x6,ok309x7,ok309x8,ok309x9,ok309x10,ok309x11,ok309x12,ok309x13,ok309x14,ok309x15,ok309x16,ok309x17,ok309x18,ok309x19,ok309x20,ok309x21,ok309x22,ok309x23,ok309x24,ok309x25,ok309x26,ok309x27,ok309x28,ok309x29,ok309x30,ok309x31,ok309x32,ok309x33,ok309x34,ok309x35,ok309x36,ok309x37,ok309x38,ok309x39,ok309x40,ok309x41,ok309x42,ok309x43,ok309x44,ok309x45,ok309x46,ok309x47,ok309x48,ok309x49,ok309x50,ok309x51,ok309x52,ok309x53,ok309x54,ok309x55,ok309x56,ok309x57,ok309x58,ok309x59,ok309x60,ok309x61,ok309x62,ok309x63,Bool.or_self,Bool.not_false]
def rows309 : List Row := [r309]
theorem all309 : ∀ d ∈ rows309.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows309,pass309])
end PowerfulEuclid.Cube
