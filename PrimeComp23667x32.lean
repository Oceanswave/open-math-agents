import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5272292245745197, 3, 3147472636136451, 914432634891755, 3, 1681334640888974, 5, 3, 4513634604508452, 11, 3, 5, 4423855293190564, 3, 13, 29, 3, 717030231060725, 89, 3, 7, 5, 3, 79, 6095237764813497, 3, 5, 7, 3, 163, 101, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23667 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23667 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 189337≤d) (hi : d<189593) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23667+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
