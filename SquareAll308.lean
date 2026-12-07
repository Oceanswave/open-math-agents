import Square308x0
import Square308x4
import Square308x8
import Square308x12
import Square308x16
import Square308x20
import Square308x24
import Square308x28
import Square308x32
import Square308x36
import Square308x40
import Square308x44
import Square308x48
import Square308x52
import Square308x56
import Square308x60
namespace PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 50000 in
private theorem parts308 : r308.triple.rs=slope308x0 ++ slope308x1 ++ slope308x2 ++ slope308x3 ++ slope308x4 ++ slope308x5 ++ slope308x6 ++ slope308x7 ++ slope308x8 ++ slope308x9 ++ slope308x10 ++ slope308x11 ++ slope308x12 ++ slope308x13 ++ slope308x14 ++ slope308x15 ++ slope308x16 ++ slope308x17 ++ slope308x18 ++ slope308x19 ++ slope308x20 ++ slope308x21 ++ slope308x22 ++ slope308x23 ++ slope308x24 ++ slope308x25 ++ slope308x26 ++ slope308x27 ++ slope308x28 ++ slope308x29 ++ slope308x30 ++ slope308x31 ++ slope308x32 ++ slope308x33 ++ slope308x34 ++ slope308x35 ++ slope308x36 ++ slope308x37 ++ slope308x38 ++ slope308x39 ++ slope308x40 ++ slope308x41 ++ slope308x42 ++ slope308x43 ++ slope308x44 ++ slope308x45 ++ slope308x46 ++ slope308x47 ++ slope308x48 ++ slope308x49 ++ slope308x50 ++ slope308x51 ++ slope308x52 ++ slope308x53 ++ slope308x54 ++ slope308x55 ++ slope308x56 ++ slope308x57 ++ slope308x58 ++ slope308x59 ++ slope308x60 ++ slope308x61 ++ slope308x62 ++ slope308x63 := by decide +kernel
theorem sq308 : SquareGoal r308.D := by
  apply checked
  unfold test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r308.triple.rs.any (checkSlope r308.D)))=true
  rw [parts308]
  simp only [List.any_append,clear308x0,clear308x1,clear308x2,clear308x3,clear308x4,clear308x5,clear308x6,clear308x7,clear308x8,clear308x9,clear308x10,clear308x11,clear308x12,clear308x13,clear308x14,clear308x15,clear308x16,clear308x17,clear308x18,clear308x19,clear308x20,clear308x21,clear308x22,clear308x23,clear308x24,clear308x25,clear308x26,clear308x27,clear308x28,clear308x29,clear308x30,clear308x31,clear308x32,clear308x33,clear308x34,clear308x35,clear308x36,clear308x37,clear308x38,clear308x39,clear308x40,clear308x41,clear308x42,clear308x43,clear308x44,clear308x45,clear308x46,clear308x47,clear308x48,clear308x49,clear308x50,clear308x51,clear308x52,clear308x53,clear308x54,clear308x55,clear308x56,clear308x57,clear308x58,clear308x59,clear308x60,clear308x61,clear308x62,clear308x63,Bool.or_self,Bool.not_false]
end PowerfulEuclid.Cube.Primitive
