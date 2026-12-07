import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 17, 3, 5, 277, 3, 16748324641523071, 23158420479116066, 3, 11, 73, 3, 7, 5, 3, 1442050685859114, 139, 3, 5, 7, 3, 13544387543278619, 13, 3, 23957563616291745, 89, 3, 181, 5, 3, 257, 11, 3, 5, 5251715039300307, 3, 15710782617251038, 18884434018260599, 3, 83, 7, 3, 11, 5, 3, 12663918151280806, 521, 3, 5, 17263824945837169, 3, 12175233405021586, 17, 3, 7, 61, 3, 103, 5, 3, 13902224433646951, 7, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37010 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37010 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 296081≤d) (hi : d<296593) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37010+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
