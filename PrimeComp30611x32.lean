import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5200249700963619, 8295210028322857, 3, 53, 257, 3, 7, 5, 3, 487, 199, 3, 5, 7, 3, 491, 89, 3, 12661724266622314, 317, 3, 41, 5, 3, 19, 13, 3, 5, 11, 3, 4370540868668283, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30611 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30611 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 244889≤d) (hi : d<245145) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30611+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
