import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4900980688339235, 5, 3, 7, 3329892845090561, 3, 5, 17, 3, 11, 7, 3, 113, 271, 3, 37, 5, 3, 251, 270674670642029, 3, 5, 13, 3, 7, 882188441151330, 3, 269, 5825549017347369, 3, 8229828684243512, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25427 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25427 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 203417≤d) (hi : d<203673) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25427+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
