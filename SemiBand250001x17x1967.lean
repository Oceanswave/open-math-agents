import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [2736835628901, 5, 3, 912490246578, 13, 3, 5, 17, 3, 2688620060029, 657363419762, 3, 71, 7, 3, 101, 5, 3, 2138704187842, 3770730158808, 3, 5, 1362409670720, 3, 17, 1951948879189, 3, 7, 11, 3, 13, 5, 3, 2298639038850, 7, 3, 5, 1455892161343, 3, 11, 1881431960952, 3, 3658487897518, 13, 3, 1057679912660, 5, 3, 7, 127, 3, 5, 29, 3, 19, 7, 3, 1858395324141, 17, 3, 3427118649659, 5, 3, 109, 778117884277, 3, 5, 42355736793, 3, 7, 43, 3, 11, 19, 3, 17, 5, 3, 4170237949615, 482756483969, 3, 5, 13, 3, 61, 218200412286, 3, 360408136151, 41, 3, 7, 5, 3, 1357220244262, 11, 3, 5, 7, 3, 1887011447741, 23, 3, 2115964991323, 3365534864271, 3, 11, 5, 3, 13, 17, 3, 5, 588502426016, 3, 3888180961592, 3793883541524, 3, 2447648840523, 7, 3, 59, 5, 3, 23, 331956694424, 3, 5, 11]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 1967 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x1967 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 15737≤q) (hi : q<16761) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1967+128
  omega
end PowerfulEuclid.Cube.Primitive
