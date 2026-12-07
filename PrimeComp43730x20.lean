import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [27773862967517528, 39634559952663764, 3, 5, 181, 3, 73, 31, 3, 3084036592202970, 11, 3, 7, 5, 3, 19, 269, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43730 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43730 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 349841≤d) (hi : d<350001) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43730+20
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
