import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 7, 149, 3, 913708177512922, 17104772838748816, 3, 101, 5, 3, 17, 173, 3, 5, 11, 3, 5950600042435584, 16365248644565452, 3, 15957891232298085, 29, 3, 7, 5, 3, 11, 79, 3, 5, 7, 3, 14436079803274918, 19, 3, 43, 53, 3, 23, 5, 3, 10285143092575817, 263, 3, 5, 17, 3, 15009225036243038, 11, 3, 29, 7, 3, 13619027327341925, 5, 3, 47, 181, 3, 5, 4901354379258649, 3, 17, 12542697731780571]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32274 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32274 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 258193≤d) (hi : d<258705) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32274+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
