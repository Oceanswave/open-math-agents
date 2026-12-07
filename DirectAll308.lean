import Direct308x0
import Direct308x4
import Direct308x8
import Direct308x12
import Direct308x16
import Direct308x20
import Direct308x24
import Direct308x28
import Direct308x32
import Direct308x36
import Direct308x40
import Direct308x44
import Direct308x48
import Direct308x52
import Direct308x56
import Direct308x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks308 : r308.triple.rs=part308x0 ++ part308x1 ++ part308x2 ++ part308x3 ++ part308x4 ++ part308x5 ++ part308x6 ++ part308x7 ++ part308x8 ++ part308x9 ++ part308x10 ++ part308x11 ++ part308x12 ++ part308x13 ++ part308x14 ++ part308x15 ++ part308x16 ++ part308x17 ++ part308x18 ++ part308x19 ++ part308x20 ++ part308x21 ++ part308x22 ++ part308x23 ++ part308x24 ++ part308x25 ++ part308x26 ++ part308x27 ++ part308x28 ++ part308x29 ++ part308x30 ++ part308x31 ++ part308x32 ++ part308x33 ++ part308x34 ++ part308x35 ++ part308x36 ++ part308x37 ++ part308x38 ++ part308x39 ++ part308x40 ++ part308x41 ++ part308x42 ++ part308x43 ++ part308x44 ++ part308x45 ++ part308x46 ++ part308x47 ++ part308x48 ++ part308x49 ++ part308x50 ++ part308x51 ++ part308x52 ++ part308x53 ++ part308x54 ++ part308x55 ++ part308x56 ++ part308x57 ++ part308x58 ++ part308x59 ++ part308x60 ++ part308x61 ++ part308x62 ++ part308x63 := by decide +kernel
private theorem pass308 : Sieve.Direct.test r308=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r308.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)))=true
  rw [blocks308]
  simp only [List.any_append,ok308x0,ok308x1,ok308x2,ok308x3,ok308x4,ok308x5,ok308x6,ok308x7,ok308x8,ok308x9,ok308x10,ok308x11,ok308x12,ok308x13,ok308x14,ok308x15,ok308x16,ok308x17,ok308x18,ok308x19,ok308x20,ok308x21,ok308x22,ok308x23,ok308x24,ok308x25,ok308x26,ok308x27,ok308x28,ok308x29,ok308x30,ok308x31,ok308x32,ok308x33,ok308x34,ok308x35,ok308x36,ok308x37,ok308x38,ok308x39,ok308x40,ok308x41,ok308x42,ok308x43,ok308x44,ok308x45,ok308x46,ok308x47,ok308x48,ok308x49,ok308x50,ok308x51,ok308x52,ok308x53,ok308x54,ok308x55,ok308x56,ok308x57,ok308x58,ok308x59,ok308x60,ok308x61,ok308x62,ok308x63,Bool.or_self,Bool.not_false]
def rows308 : List Row := [r308]
theorem all308 : ∀ d ∈ rows308.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows308,pass308])
end PowerfulEuclid.Cube
