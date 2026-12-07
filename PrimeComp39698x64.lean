import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 13936033623418037, 3, 20920134270825038, 27596947292810106, 3, 191, 43, 3, 31, 5, 3, 7, 269, 3, 5, 11, 3, 707950062894935, 7, 3, 29, 197, 3, 25927933604403992, 5, 3, 11, 283, 3, 5, 59, 3, 7, 1875104832118891, 3, 41, 127, 3, 107, 5, 3, 3148739085675852, 23, 3, 5, 109, 3, 18046326242452124, 11, 3, 13, 25106018889595867, 3, 7, 5, 3, 19, 47, 3, 5, 7, 3, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39698 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39698 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 317585≤d) (hi : d<318097) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39698+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
