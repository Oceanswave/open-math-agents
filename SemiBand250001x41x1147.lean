import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 29, 3, 247538487576, 13, 3, 7, 607286079291, 3, 353130058861, 5, 3, 463409804227, 7, 3, 5, 67, 3, 19, 298648947785, 3, 47, 11, 3, 609824650737, 5, 3, 7, 97, 3, 5, 27256130599, 3, 11, 7, 3, 807282661048, 19, 3, 807601377724, 5, 3, 615657284804, 13, 3, 5, 41, 3, 7, 61, 3, 53, 269973789506, 3, 59, 5, 3, 31, 680649869161, 3, 5, 17, 3, 894552792575, 308583061921, 3, 11, 184187253400, 3, 7, 5, 3, 43, 520059222827, 3, 5, 7, 3, 17, 771354467126, 3, 304336402154, 13, 3, 453333951630, 5, 3, 41, 11, 3, 5, 23, 3, 793028258231, 19, 3, 37, 7, 3, 11, 5, 3, 73, 583122274519, 3, 5, 79, 3, 13, 89, 3, 7, 17, 3, 23, 5, 3, 29, 7, 3, 5, 11, 3, 166244371977, 341577356866, 3, 562255953618]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 1147 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x1147 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 9177≤q) (hi : q<10201) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1147+128
  omega
end PowerfulEuclid.Cube.Primitive
