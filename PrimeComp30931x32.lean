import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 10653872917763233, 17, 3, 14466091584717155, 281, 3, 11, 5, 3, 13694263594473984, 11980676504701246, 3, 5, 6596105695588216, 3, 2497500235454553, 227, 3, 17, 7, 3, 322024055829370]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30931 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30931 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 247449≤d) (hi : d<247705) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30931+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
