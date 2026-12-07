import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [43, 3, 153818079192329, 19, 3, 7, 5, 3, 15814582083975117, 9832131968258568, 3, 5, 7, 3, 47, 193, 3, 28535609651467407, 29, 3, 21294900148980488, 5, 3, 131, 13, 3, 5, 53, 3, 241, 41, 3, 11, 7, 3, 28303122444664757, 5, 3, 27158640336641987, 14749472259788523, 3, 5, 23, 3, 127, 17, 3, 7, 24388985975051404, 3, 13, 5, 3, 163, 7, 3, 5, 293, 3, 19685881724705848, 19, 3, 17, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38802 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38802 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 310417≤d) (hi : d<310929) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38802+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
