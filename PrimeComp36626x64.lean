import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [113, 71, 3, 13, 7, 3, 227, 5, 3, 3176236768614205, 23, 3, 5, 19, 3, 24634383438459314, 13, 3, 7, 11, 3, 6451923169577031, 5, 3, 23407616195720011, 7, 3, 5, 17, 3, 11, 8821443536077092, 3, 23, 313, 3, 241, 5, 3, 7, 17880354521986022, 3, 5, 31, 3, 17, 7, 3, 29, 181, 3, 19, 5, 3, 19550991228444950, 13, 3, 5, 10909962248193447, 3, 7, 127, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36626 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36626 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 293009≤d) (hi : d<293521) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36626+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
