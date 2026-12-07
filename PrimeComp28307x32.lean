import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 5, 3, 23, 293, 3, 5, 7, 3, 359, 19, 3, 6646880161333284, 71, 3, 13, 5, 3, 5785309907765638, 2200279023536381, 3, 5, 11, 3, 1721779155443637, 8809049214315998, 3, 83, 7, 3, 7374284197783721, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28307 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28307 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 226457≤d) (hi : d<226713) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28307+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
