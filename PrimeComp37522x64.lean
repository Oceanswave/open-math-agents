import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 26787524451575749, 3, 7, 331, 3, 5985503698224457, 113, 3, 19, 5, 3, 467, 11, 3, 5, 13, 3, 37, 233, 3, 29, 67, 3, 7, 5, 3, 71, 19, 3, 5, 7, 3, 23, 53, 3, 269, 337237155544516, 3, 24024900942523163, 5, 3, 13, 397, 3, 5, 11, 3, 24212574083637791, 17, 3, 12053283781328411, 7, 3, 521, 5, 3, 11, 24658103429374989, 3, 5, 12356509867072552, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37522 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37522 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 300177≤d) (hi : d<300689) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37522+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
