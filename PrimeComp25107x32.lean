import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [353, 3, 37, 316891037594620, 3, 79, 5, 3, 7, 3692791982285994, 3, 5, 103, 3, 73, 7, 3, 13, 19, 3, 179, 5, 3, 127, 491672455526141, 3, 5, 1813467398266570, 3, 7, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25107 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25107 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 200857≤d) (hi : d<201113) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25107+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
