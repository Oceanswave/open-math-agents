import Square311x0
import Square311x4
import Square311x8
import Square311x12
import Square311x16
import Square311x20
import Square311x24
import Square311x28
import Square311x32
import Square311x36
import Square311x40
import Square311x44
import Square311x48
import Square311x52
import Square311x56
import Square311x60
namespace PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 50000 in
private theorem parts311 : r311.triple.rs=slope311x0 ++ slope311x1 ++ slope311x2 ++ slope311x3 ++ slope311x4 ++ slope311x5 ++ slope311x6 ++ slope311x7 ++ slope311x8 ++ slope311x9 ++ slope311x10 ++ slope311x11 ++ slope311x12 ++ slope311x13 ++ slope311x14 ++ slope311x15 ++ slope311x16 ++ slope311x17 ++ slope311x18 ++ slope311x19 ++ slope311x20 ++ slope311x21 ++ slope311x22 ++ slope311x23 ++ slope311x24 ++ slope311x25 ++ slope311x26 ++ slope311x27 ++ slope311x28 ++ slope311x29 ++ slope311x30 ++ slope311x31 ++ slope311x32 ++ slope311x33 ++ slope311x34 ++ slope311x35 ++ slope311x36 ++ slope311x37 ++ slope311x38 ++ slope311x39 ++ slope311x40 ++ slope311x41 ++ slope311x42 ++ slope311x43 ++ slope311x44 ++ slope311x45 ++ slope311x46 ++ slope311x47 ++ slope311x48 ++ slope311x49 ++ slope311x50 ++ slope311x51 ++ slope311x52 ++ slope311x53 ++ slope311x54 ++ slope311x55 ++ slope311x56 ++ slope311x57 ++ slope311x58 ++ slope311x59 ++ slope311x60 ++ slope311x61 ++ slope311x62 ++ slope311x63 := by decide +kernel
theorem sq311 : SquareGoal r311.D := by
  apply checked
  unfold test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r311.triple.rs.any (checkSlope r311.D)))=true
  rw [parts311]
  simp only [List.any_append,clear311x0,clear311x1,clear311x2,clear311x3,clear311x4,clear311x5,clear311x6,clear311x7,clear311x8,clear311x9,clear311x10,clear311x11,clear311x12,clear311x13,clear311x14,clear311x15,clear311x16,clear311x17,clear311x18,clear311x19,clear311x20,clear311x21,clear311x22,clear311x23,clear311x24,clear311x25,clear311x26,clear311x27,clear311x28,clear311x29,clear311x30,clear311x31,clear311x32,clear311x33,clear311x34,clear311x35,clear311x36,clear311x37,clear311x38,clear311x39,clear311x40,clear311x41,clear311x42,clear311x43,clear311x44,clear311x45,clear311x46,clear311x47,clear311x48,clear311x49,clear311x50,clear311x51,clear311x52,clear311x53,clear311x54,clear311x55,clear311x56,clear311x57,clear311x58,clear311x59,clear311x60,clear311x61,clear311x62,clear311x63,Bool.or_self,Bool.not_false]
end PowerfulEuclid.Cube.Primitive
