import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 3833638175698744, 7, 3, 83, 11, 3, 1516682053197085, 5, 3, 41, 101, 3, 5, 2794154143166179, 3, 7, 19, 3, 67, 191, 3, 13, 5, 3, 4265602414474829, 61, 3, 5, 5149687369096515, 3, 4462807600176890]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24595 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24595 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 196761≤d) (hi : d<197017) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24595+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
