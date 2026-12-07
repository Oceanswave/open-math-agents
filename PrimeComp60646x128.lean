import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 108641167861384826, 100329190134778567, 3, 5, 7, 3, 139, 29, 3, 373, 67, 3, 79, 5, 3, 53, 13, 3, 5, 11, 3, 23, 61, 3, 19, 7, 3, 18567383388391281, 5, 3, 11, 587, 3, 5, 257, 3, 29, 109401792426874292, 3, 7, 127, 3, 13, 5, 3, 113, 7, 3, 5, 99528983633494870, 3, 81197034224590624, 11, 3, 83, 13, 3, 45941040249638712, 5, 3, 7, 29514380196316656, 3, 5, 191, 3, 108761537593283411, 7, 3, 43872305238397872, 263, 3, 96138056059302273, 5, 3, 31, 17, 3, 5, 76080123613782476, 3, 7, 43, 3, 97, 11, 3, 647, 5, 3, 23, 79, 3, 5, 13, 3, 11, 68808825562389588, 3, 96588212340818174, 19, 3, 7, 5, 3, 41550800395681867, 31, 3, 5, 7, 3, 313, 241, 3, 101, 47, 3, 41, 5, 3, 13, 53, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60646 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60646 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 485169≤d) (hi : d<486193) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60646+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
