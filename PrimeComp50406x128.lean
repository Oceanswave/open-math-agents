import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 13, 3, 40421663696018073, 43, 3, 19, 151, 3, 11, 5, 3, 7, 14388779886662059, 3, 5, 17, 3, 109, 7, 3, 37506694045561656, 439, 3, 313, 5, 3, 13, 23, 3, 5, 11, 3, 7, 48530651858174291, 3, 48998093592982434, 347, 3, 13748297064527689, 5, 3, 11, 173, 3, 5, 37, 3, 53139793261151930, 103, 3, 23, 47828663556982237, 3, 7, 5, 3, 39417654847267649, 45304631435075696, 3, 5, 7, 3, 19, 11, 3, 13, 17, 3, 59275189152585573, 5, 3, 283, 14625602297324716, 3, 5, 131, 3, 17132018587381455, 13, 3, 53, 7, 3, 17, 5, 3, 31, 63347938283892444, 3, 5, 28097046180244061, 3, 13197351773069626, 45665838030634871, 3, 7, 11, 3, 29, 5, 3, 33923024040402663, 7, 3, 5, 57355003778284532, 3, 11, 41, 3, 47, 40537090309840475, 3, 57055016579440859, 5, 3, 7, 13, 3, 5, 547, 3, 17493555502393648, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50406 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50406 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 403249≤d) (hi : d<404273) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50406+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
