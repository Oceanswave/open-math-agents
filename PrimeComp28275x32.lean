import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6250916277206094, 3, 6921309755949200, 5, 3, 6354180267101857, 61, 3, 5, 353, 3, 7, 23, 3, 6969617358977392, 17, 3, 3761622256462088, 5, 3, 41, 11, 3, 5, 31, 3, 1907393844138665, 257, 3, 10540617043788610, 127, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28275 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28275 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 226201≤d) (hi : d<226457) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28275+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
