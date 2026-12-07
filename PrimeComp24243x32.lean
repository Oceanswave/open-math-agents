import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 73, 47, 3, 5, 6288202865692688, 3, 19, 4347262375637455, 3, 7, 61, 3, 2661814419919862, 5, 3, 421, 7, 3, 5, 2959817483432405, 3, 13, 83, 3, 31, 11, 3, 277, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24243 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24243 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 193945≤d) (hi : d<194201) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24243+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
