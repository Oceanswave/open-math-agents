import Direct307x0
import Direct307x4
import Direct307x8
import Direct307x12
import Direct307x16
import Direct307x20
import Direct307x24
import Direct307x28
import Direct307x32
import Direct307x36
import Direct307x40
import Direct307x44
import Direct307x48
import Direct307x52
import Direct307x56
import Direct307x60
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
set_option maxRecDepth 50000 in
private theorem blocks307 : r307.triple.rs=part307x0 ++ part307x1 ++ part307x2 ++ part307x3 ++ part307x4 ++ part307x5 ++ part307x6 ++ part307x7 ++ part307x8 ++ part307x9 ++ part307x10 ++ part307x11 ++ part307x12 ++ part307x13 ++ part307x14 ++ part307x15 ++ part307x16 ++ part307x17 ++ part307x18 ++ part307x19 ++ part307x20 ++ part307x21 ++ part307x22 ++ part307x23 ++ part307x24 ++ part307x25 ++ part307x26 ++ part307x27 ++ part307x28 ++ part307x29 ++ part307x30 ++ part307x31 ++ part307x32 ++ part307x33 ++ part307x34 ++ part307x35 ++ part307x36 ++ part307x37 ++ part307x38 ++ part307x39 ++ part307x40 ++ part307x41 ++ part307x42 ++ part307x43 ++ part307x44 ++ part307x45 ++ part307x46 ++ part307x47 ++ part307x48 ++ part307x49 ++ part307x50 ++ part307x51 ++ part307x52 ++ part307x53 ++ part307x54 ++ part307x55 ++ part307x56 ++ part307x57 ++ part307x58 ++ part307x59 ++ part307x60 ++ part307x61 ++ part307x62 ++ part307x63 := by decide +kernel
private theorem pass307 : Sieve.Direct.test r307=true := by
  unfold Sieve.Direct.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r307.triple.rs.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)))=true
  rw [blocks307]
  simp only [List.any_append,ok307x0,ok307x1,ok307x2,ok307x3,ok307x4,ok307x5,ok307x6,ok307x7,ok307x8,ok307x9,ok307x10,ok307x11,ok307x12,ok307x13,ok307x14,ok307x15,ok307x16,ok307x17,ok307x18,ok307x19,ok307x20,ok307x21,ok307x22,ok307x23,ok307x24,ok307x25,ok307x26,ok307x27,ok307x28,ok307x29,ok307x30,ok307x31,ok307x32,ok307x33,ok307x34,ok307x35,ok307x36,ok307x37,ok307x38,ok307x39,ok307x40,ok307x41,ok307x42,ok307x43,ok307x44,ok307x45,ok307x46,ok307x47,ok307x48,ok307x49,ok307x50,ok307x51,ok307x52,ok307x53,ok307x54,ok307x55,ok307x56,ok307x57,ok307x58,ok307x59,ok307x60,ok307x61,ok307x62,ok307x63,Bool.or_self,Bool.not_false]
def rows307 : List Row := [r307]
theorem all307 : ∀ d ∈ rows307.map Row.D, Goal d := Sieve.Direct.listed (by simp [rows307,pass307])
end PowerfulEuclid.Cube
