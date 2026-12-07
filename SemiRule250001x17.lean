import SemiBand250001x17x1839
import SemiBand250001x17x1967
import SemiBand250001x17x2095
import SemiBand250001x17x2223
import SemiBand250001x17x2351
import SemiBand250001x17x2479
import SemiBand250001x17x2607
import SemiBand250001x17x2735
import SemiBand250001x17x2863
import SemiBand250001x17x2991
import SemiBand250001x17x3119
import SemiBand250001x17x3247
import SemiBand250001x17x3375
import SemiBand250001x17x3503
import SemiBand250001x17x3631
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x17 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 250001≤17*q) (hi : 17*q<500001) : SquareGoal (17*q) := by
  by_cases h1839 : q<15737
  · exact semi250001x17x1839 qp qm lt mod (by clear mod;omega) h1839
  by_cases h1967 : q<16761
  · exact semi250001x17x1967 qp qm lt mod (by clear mod;omega) h1967
  by_cases h2095 : q<17785
  · exact semi250001x17x2095 qp qm lt mod (by clear mod;omega) h2095
  by_cases h2223 : q<18809
  · exact semi250001x17x2223 qp qm lt mod (by clear mod;omega) h2223
  by_cases h2351 : q<19833
  · exact semi250001x17x2351 qp qm lt mod (by clear mod;omega) h2351
  by_cases h2479 : q<20857
  · exact semi250001x17x2479 qp qm lt mod (by clear mod;omega) h2479
  by_cases h2607 : q<21881
  · exact semi250001x17x2607 qp qm lt mod (by clear mod;omega) h2607
  by_cases h2735 : q<22905
  · exact semi250001x17x2735 qp qm lt mod (by clear mod;omega) h2735
  by_cases h2863 : q<23929
  · exact semi250001x17x2863 qp qm lt mod (by clear mod;omega) h2863
  by_cases h2991 : q<24953
  · exact semi250001x17x2991 qp qm lt mod (by clear mod;omega) h2991
  by_cases h3119 : q<25977
  · exact semi250001x17x3119 qp qm lt mod (by clear mod;omega) h3119
  by_cases h3247 : q<27001
  · exact semi250001x17x3247 qp qm lt mod (by clear mod;omega) h3247
  by_cases h3375 : q<28025
  · exact semi250001x17x3375 qp qm lt mod (by clear mod;omega) h3375
  by_cases h3503 : q<29049
  · exact semi250001x17x3503 qp qm lt mod (by clear mod;omega) h3503
  exact semi250001x17x3631 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
