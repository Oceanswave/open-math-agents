import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [7, 31, 3, 37, 83, 3, 109, 5, 3, 79, 13, 3, 5, 378987847603, 3, 23, 29, 3, 11, 67, 3, 7, 5, 3, 2070779319454, 2822893653008, 3, 5, 7, 3, 43, 17, 3, 152783435500, 6092389498488, 3, 13, 5, 3, 4828674924949, 11, 3, 5, 107, 3, 29, 127, 3, 17, 7, 3, 11, 5, 3, 71, 4646336474913, 3, 5, 7082803038392, 3, 168886173952, 23, 3, 7, 139, 3, 61, 5, 3, 19, 7, 3, 5, 11, 3, 13, 566473843882, 3, 5228601245192, 1039970264912, 3, 2162793439606, 5, 3, 7, 4907530553702, 3, 5, 13, 3, 59, 7, 3, 5741848212716, 31, 3, 2893634050452, 5, 3, 17, 653775033418, 3, 5, 29, 3, 7, 11, 3, 103, 7502349603695, 3, 6430019518451, 5, 3, 13, 109, 3, 5, 4487295169788, 3, 53, 4810129211833, 3, 4460603463936, 3181398580387, 3, 7, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2351 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2351 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 18809≤q) (hi : q<19833) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2351+128
  omega
end PowerfulEuclid.Cube.Primitive
