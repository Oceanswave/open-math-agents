import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [41, 5, 3, 7, 11, 3, 5, 3633531064009078, 3, 3644288420184578, 7, 3, 4605317859849433, 17, 3, 11, 5, 3, 47, 4523157015794640, 3, 5, 37, 3, 7, 53, 3, 59, 29, 3, 17, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28787 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28787 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 230297≤d) (hi : d<230553) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28787+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
