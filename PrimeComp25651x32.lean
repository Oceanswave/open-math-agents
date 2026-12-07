import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 163, 5, 3, 17, 11, 3, 5, 233, 3, 7, 2727511291228115, 3, 31, 23, 3, 11, 5, 3, 13, 41, 3, 5, 293, 3, 19, 6398600878112689, 3, 3045026235211120, 5186873780717947, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25651 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25651 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 205209≤d) (hi : d<205465) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25651+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
