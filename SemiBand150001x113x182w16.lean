import SemiBand150001x113x182w8
import SemiBand150001x113x190w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x113x182w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 1457≤q) (hi : q<1585) : SquareGoal (113*q) := by
  by_cases h : q<1521
  · exact semi150001x113x182w8 qp qm lt mod lo h
  · exact semi150001x113x190w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
