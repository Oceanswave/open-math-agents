import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 397, 3, 199, 5, 3, 8291501266293045, 19, 3, 5, 11215827700049966, 3, 137, 17, 3, 13996230742885919, 7, 3, 37, 5, 3, 4873078050186067, 11, 3, 5, 5821090992092323, 3, 373, 510824397276762, 3, 7, 47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30419 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30419 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 243353≤d) (hi : d<243609) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30419+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
