import SemiBand150001x73x257w8
import SemiBand150001x73x265w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x257w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 2057≤q) (hi : q<2185) : SquareGoal (73*q) := by
  by_cases h : q<2121
  · exact semi150001x73x257w8 qp qm lt mod lo h
  · exact semi150001x73x265w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
