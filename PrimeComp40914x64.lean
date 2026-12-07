import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 31, 26062712099805522, 3, 13, 113, 3, 443, 5, 3, 7551398116570392, 34182439167127831, 3, 5, 33400231392441446, 3, 47, 13, 3, 3806493195119605, 7, 3, 23, 5, 3, 193, 559367175078978, 3, 5, 28418524650503734, 3, 11, 31, 3, 7, 83, 3, 19, 5, 3, 17, 7, 3, 5, 9242533639498072, 3, 17141699598946198, 67, 3, 41, 19023419132096188, 3, 19278621616443055, 5, 3, 7, 13, 3, 5, 163, 3, 24332224672902916, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40914 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40914 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 327313≤d) (hi : d<327825) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40914+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
