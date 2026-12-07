import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 11, 3, 23, 149, 3, 13, 5, 3, 7, 43, 3, 5, 1448101502018821, 3, 13872399412508905, 7, 3, 8586741548381028, 13, 3, 5748608554533976, 5, 3, 67, 19, 3, 5, 9190176176904631, 3, 7, 2406791036214765, 3, 4555191053007859, 11, 3, 41, 5, 3, 227, 2167776879104078, 3, 5, 193, 3, 11, 3655533619994961, 3, 7209332141454914, 23, 3, 7, 5, 3, 37, 760400526065127, 3, 5, 7, 3, 53, 9295788566928060, 3, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31826 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31826 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 254609≤d) (hi : d<255121) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31826+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
