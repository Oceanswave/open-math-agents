import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 47, 3, 5, 11, 3, 1361780894221932, 7, 3, 23, 3988658216821721, 3, 6203202043165112, 5, 3, 11, 31, 3, 5, 6558140496883643, 3, 7, 233, 3, 13, 53, 3, 19, 5, 3, 193]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23539 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23539 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 188313≤d) (hi : d<188569) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23539+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
