import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 5763168125369541, 5, 3, 7, 3870822589912839, 3, 5, 47, 3, 19, 7, 3, 337, 113, 3, 17, 5, 3, 2711141885819727, 59, 3, 5, 2341631794890852, 3, 7, 173, 3, 11, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23955 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23955 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 191641≤d) (hi : d<191897) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23955+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
