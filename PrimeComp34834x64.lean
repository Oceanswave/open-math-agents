import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 7037722674795041, 3, 5, 109, 3, 11, 23, 3, 5190652713335294, 7, 3, 29, 5, 3, 13222305528772177, 19978634571869664, 3, 5, 53, 3, 9051649741062506, 431, 3, 7, 13472058247592104, 3, 151, 5, 3, 23, 7, 3, 5, 17, 3, 31, 19, 3, 11, 13522614346050560, 3, 37, 5, 3, 7, 173, 3, 5, 15819699944033123, 3, 17, 7, 3, 43, 2636519824046858, 3, 7277922060407406, 5, 3, 131, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34834 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34834 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 278673≤d) (hi : d<279185) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34834+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
