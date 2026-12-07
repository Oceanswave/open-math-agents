import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 37, 467, 3, 7, 4326703880962269, 3, 79, 5, 3, 11, 7, 3, 5, 9240096865717095, 3, 380915023611890, 383, 3, 10697953365725138, 479, 3, 269, 5, 3, 7, 13, 3, 5, 283, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28659 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28659 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 229273≤d) (hi : d<229529) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28659+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
