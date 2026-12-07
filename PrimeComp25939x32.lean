import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 8923798474731630, 7, 3, 5, 17, 3, 4060629112629489, 251, 3, 8436803350240726, 53, 3, 191, 5, 3, 7, 13, 3, 5, 2752967305087838, 3, 17, 7, 3, 11, 2440981615292323, 3, 293, 5, 3, 373]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25939 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25939 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 207513≤d) (hi : d<207769) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25939+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
