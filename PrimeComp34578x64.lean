import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 17, 37, 3, 5, 13155092610480151, 3, 7, 19, 3, 23, 18515116549522780, 3, 31, 5, 3, 103, 59, 3, 5, 11, 3, 13, 5491037260115179, 3, 15078850077091975, 101, 3, 7, 5, 3, 11, 73, 3, 5, 7, 3, 1319377977725177, 163, 3, 3725247143044316, 18106729683812225, 3, 14795736558678208, 5, 3, 19, 439, 3, 5, 449, 3, 17, 11, 3, 13647131717442264, 7, 3, 4987425591667570, 5, 3, 13, 97]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34578 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34578 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 276625≤d) (hi : d<277137) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34578+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
