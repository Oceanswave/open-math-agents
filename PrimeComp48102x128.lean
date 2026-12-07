import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [18308780095827759, 3, 53, 11806890316340835, 3, 11, 5, 3, 7, 6855962033760717, 3, 5, 41478853797138368, 3, 73, 7, 3, 331, 50765210797108259, 3, 47, 5, 3, 3278341582237128, 131, 3, 5, 11, 3, 7, 24210517866218897, 3, 13, 16427657498438187, 3, 109, 5, 3, 11, 46271799194686599, 3, 5, 3525590905370665, 3, 17, 13, 3, 21700212033324260, 151, 3, 7, 5, 3, 601, 11541354738876545, 3, 5, 7, 3, 17501784749909651, 11, 3, 509, 16741578137855344, 3, 61, 5, 3, 31, 83, 3, 5, 15126673106030494, 3, 43, 21185078207615462, 3, 24272135051621138, 7, 3, 23, 5, 3, 7423939050554590, 13, 3, 5, 73, 3, 19, 18551955376853355, 3, 7, 11, 3, 17, 5, 3, 71, 7, 3, 5, 271, 3, 11, 31203222221626963, 3, 227, 19, 3, 13, 5, 3, 7, 29, 3, 5, 43, 3, 41, 7, 3, 29262377189871158, 13, 3, 33503891250306678, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48102 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48102 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 384817≤d) (hi : d<385841) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48102+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
