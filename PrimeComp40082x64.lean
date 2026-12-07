import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19980417013556797, 5, 3, 47, 23, 3, 5, 31728140545773414, 3, 67, 43, 3, 37, 7, 3, 19, 5, 3, 13, 53, 3, 5, 32099226123378051, 3, 71, 499, 3, 7, 11, 3, 223, 5, 3, 61, 7, 3, 5, 13131750982384991, 3, 11, 17, 3, 257, 29, 3, 7923478831450994, 5, 3, 7, 37, 3, 5, 12752685776755096, 3, 547, 7, 3, 13, 317, 3, 59, 5, 3, 337]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40082 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40082 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 320657≤d) (hi : d<321169) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40082+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
