import Square312x0
import Square312x4
import Square312x8
import Square312x12
import Square312x16
import Square312x20
import Square312x24
import Square312x28
import Square312x32
import Square312x36
import Square312x40
import Square312x44
import Square312x48
import Square312x52
import Square312x56
import Square312x60
namespace PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 50000 in
private theorem parts312 : r312.triple.rs=slope312x0 ++ slope312x1 ++ slope312x2 ++ slope312x3 ++ slope312x4 ++ slope312x5 ++ slope312x6 ++ slope312x7 ++ slope312x8 ++ slope312x9 ++ slope312x10 ++ slope312x11 ++ slope312x12 ++ slope312x13 ++ slope312x14 ++ slope312x15 ++ slope312x16 ++ slope312x17 ++ slope312x18 ++ slope312x19 ++ slope312x20 ++ slope312x21 ++ slope312x22 ++ slope312x23 ++ slope312x24 ++ slope312x25 ++ slope312x26 ++ slope312x27 ++ slope312x28 ++ slope312x29 ++ slope312x30 ++ slope312x31 ++ slope312x32 ++ slope312x33 ++ slope312x34 ++ slope312x35 ++ slope312x36 ++ slope312x37 ++ slope312x38 ++ slope312x39 ++ slope312x40 ++ slope312x41 ++ slope312x42 ++ slope312x43 ++ slope312x44 ++ slope312x45 ++ slope312x46 ++ slope312x47 ++ slope312x48 ++ slope312x49 ++ slope312x50 ++ slope312x51 ++ slope312x52 ++ slope312x53 ++ slope312x54 ++ slope312x55 ++ slope312x56 ++ slope312x57 ++ slope312x58 ++ slope312x59 ++ slope312x60 ++ slope312x61 ++ slope312x62 ++ slope312x63 := by decide +kernel
theorem sq312 : SquareGoal r312.D := by
  apply checked
  unfold test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r312.triple.rs.any (checkSlope r312.D)))=true
  rw [parts312]
  simp only [List.any_append,clear312x0,clear312x1,clear312x2,clear312x3,clear312x4,clear312x5,clear312x6,clear312x7,clear312x8,clear312x9,clear312x10,clear312x11,clear312x12,clear312x13,clear312x14,clear312x15,clear312x16,clear312x17,clear312x18,clear312x19,clear312x20,clear312x21,clear312x22,clear312x23,clear312x24,clear312x25,clear312x26,clear312x27,clear312x28,clear312x29,clear312x30,clear312x31,clear312x32,clear312x33,clear312x34,clear312x35,clear312x36,clear312x37,clear312x38,clear312x39,clear312x40,clear312x41,clear312x42,clear312x43,clear312x44,clear312x45,clear312x46,clear312x47,clear312x48,clear312x49,clear312x50,clear312x51,clear312x52,clear312x53,clear312x54,clear312x55,clear312x56,clear312x57,clear312x58,clear312x59,clear312x60,clear312x61,clear312x62,clear312x63,Bool.or_self,Bool.not_false]
end PowerfulEuclid.Cube.Primitive
