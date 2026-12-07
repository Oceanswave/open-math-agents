import Square307x0
import Square307x4
import Square307x8
import Square307x12
import Square307x16
import Square307x20
import Square307x24
import Square307x28
import Square307x32
import Square307x36
import Square307x40
import Square307x44
import Square307x48
import Square307x52
import Square307x56
import Square307x60
namespace PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 50000 in
private theorem parts307 : r307.triple.rs=slope307x0 ++ slope307x1 ++ slope307x2 ++ slope307x3 ++ slope307x4 ++ slope307x5 ++ slope307x6 ++ slope307x7 ++ slope307x8 ++ slope307x9 ++ slope307x10 ++ slope307x11 ++ slope307x12 ++ slope307x13 ++ slope307x14 ++ slope307x15 ++ slope307x16 ++ slope307x17 ++ slope307x18 ++ slope307x19 ++ slope307x20 ++ slope307x21 ++ slope307x22 ++ slope307x23 ++ slope307x24 ++ slope307x25 ++ slope307x26 ++ slope307x27 ++ slope307x28 ++ slope307x29 ++ slope307x30 ++ slope307x31 ++ slope307x32 ++ slope307x33 ++ slope307x34 ++ slope307x35 ++ slope307x36 ++ slope307x37 ++ slope307x38 ++ slope307x39 ++ slope307x40 ++ slope307x41 ++ slope307x42 ++ slope307x43 ++ slope307x44 ++ slope307x45 ++ slope307x46 ++ slope307x47 ++ slope307x48 ++ slope307x49 ++ slope307x50 ++ slope307x51 ++ slope307x52 ++ slope307x53 ++ slope307x54 ++ slope307x55 ++ slope307x56 ++ slope307x57 ++ slope307x58 ++ slope307x59 ++ slope307x60 ++ slope307x61 ++ slope307x62 ++ slope307x63 := by decide +kernel
theorem sq307 : SquareGoal r307.D := by
  apply checked
  unfold test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r307.triple.rs.any (checkSlope r307.D)))=true
  rw [parts307]
  simp only [List.any_append,clear307x0,clear307x1,clear307x2,clear307x3,clear307x4,clear307x5,clear307x6,clear307x7,clear307x8,clear307x9,clear307x10,clear307x11,clear307x12,clear307x13,clear307x14,clear307x15,clear307x16,clear307x17,clear307x18,clear307x19,clear307x20,clear307x21,clear307x22,clear307x23,clear307x24,clear307x25,clear307x26,clear307x27,clear307x28,clear307x29,clear307x30,clear307x31,clear307x32,clear307x33,clear307x34,clear307x35,clear307x36,clear307x37,clear307x38,clear307x39,clear307x40,clear307x41,clear307x42,clear307x43,clear307x44,clear307x45,clear307x46,clear307x47,clear307x48,clear307x49,clear307x50,clear307x51,clear307x52,clear307x53,clear307x54,clear307x55,clear307x56,clear307x57,clear307x58,clear307x59,clear307x60,clear307x61,clear307x62,clear307x63,Bool.or_self,Bool.not_false]
end PowerfulEuclid.Cube.Primitive
