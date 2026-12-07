import SemiBand500001x17x3677
import SemiBand500001x17x3933
import SemiBand500001x17x4189
import SemiBand500001x17x4445
import SemiBand500001x17x4701
import SemiBand500001x17x4957
import SemiBand500001x17x5213
import SemiBand500001x17x5469
import SemiBand500001x17x5725
import SemiBand500001x17x5981
import SemiBand500001x17x6237
import SemiBand500001x17x6493
import SemiBand500001x17x6749
import SemiBand500001x17x7005
import SemiBand500001x17x7261
import SemiBand500001x17x7517
import SemiBand500001x17x7773
import SemiBand500001x17x8029
import SemiBand500001x17x8285
import SemiBand500001x17x8541
import SemiBand500001x17x8797
import SemiBand500001x17x9053
import SemiBand500001x17x9309
import SemiBand500001x17x9565
import SemiBand500001x17x9821
import SemiBand500001x17x10077
import SemiBand500001x17x10333
import SemiBand500001x17x10589
import SemiBand500001x17x10845
import SemiBand500001x17x11101
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x17 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 500001≤17*q) (hi : 17*q<1520417) : SquareGoal (17*q) := by
  by_cases h3677 : q<31465
  · exact semi500001x17x3677 qp qm lt mod (by omega) h3677
  by_cases h3933 : q<33513
  · exact semi500001x17x3933 qp qm lt mod (by omega) h3933
  by_cases h4189 : q<35561
  · exact semi500001x17x4189 qp qm lt mod (by omega) h4189
  by_cases h4445 : q<37609
  · exact semi500001x17x4445 qp qm lt mod (by omega) h4445
  by_cases h4701 : q<39657
  · exact semi500001x17x4701 qp qm lt mod (by omega) h4701
  by_cases h4957 : q<41705
  · exact semi500001x17x4957 qp qm lt mod (by omega) h4957
  by_cases h5213 : q<43753
  · exact semi500001x17x5213 qp qm lt mod (by omega) h5213
  by_cases h5469 : q<45801
  · exact semi500001x17x5469 qp qm lt mod (by omega) h5469
  by_cases h5725 : q<47849
  · exact semi500001x17x5725 qp qm lt mod (by omega) h5725
  by_cases h5981 : q<49897
  · exact semi500001x17x5981 qp qm lt mod (by omega) h5981
  by_cases h6237 : q<51945
  · exact semi500001x17x6237 qp qm lt mod (by omega) h6237
  by_cases h6493 : q<53993
  · exact semi500001x17x6493 qp qm lt mod (by omega) h6493
  by_cases h6749 : q<56041
  · exact semi500001x17x6749 qp qm lt mod (by omega) h6749
  by_cases h7005 : q<58089
  · exact semi500001x17x7005 qp qm lt mod (by omega) h7005
  by_cases h7261 : q<60137
  · exact semi500001x17x7261 qp qm lt mod (by omega) h7261
  by_cases h7517 : q<62185
  · exact semi500001x17x7517 qp qm lt mod (by omega) h7517
  by_cases h7773 : q<64233
  · exact semi500001x17x7773 qp qm lt mod (by omega) h7773
  by_cases h8029 : q<66281
  · exact semi500001x17x8029 qp qm lt mod (by omega) h8029
  by_cases h8285 : q<68329
  · exact semi500001x17x8285 qp qm lt mod (by omega) h8285
  by_cases h8541 : q<70377
  · exact semi500001x17x8541 qp qm lt mod (by omega) h8541
  by_cases h8797 : q<72425
  · exact semi500001x17x8797 qp qm lt mod (by omega) h8797
  by_cases h9053 : q<74473
  · exact semi500001x17x9053 qp qm lt mod (by omega) h9053
  by_cases h9309 : q<76521
  · exact semi500001x17x9309 qp qm lt mod (by omega) h9309
  by_cases h9565 : q<78569
  · exact semi500001x17x9565 qp qm lt mod (by omega) h9565
  by_cases h9821 : q<80617
  · exact semi500001x17x9821 qp qm lt mod (by omega) h9821
  by_cases h10077 : q<82665
  · exact semi500001x17x10077 qp qm lt mod (by omega) h10077
  by_cases h10333 : q<84713
  · exact semi500001x17x10333 qp qm lt mod (by omega) h10333
  by_cases h10589 : q<86761
  · exact semi500001x17x10589 qp qm lt mod (by omega) h10589
  by_cases h10845 : q<88809
  · exact semi500001x17x10845 qp qm lt mod (by omega) h10845
  exact semi500001x17x11101 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
