import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 55267575911478602, 3, 271, 7, 3, 571, 50406921884129366, 3, 37, 5, 3, 179, 11, 3, 5, 31, 3, 7, 31181994175332581, 3, 12615250553975073, 367, 3, 11, 5, 3, 54937028964699388, 13, 3, 5, 17913015480770623, 3, 14913329778360691, 61, 3, 359, 19, 3, 7, 5, 3, 27108965193630822, 26002120072933274, 3, 5, 7, 3, 109, 17, 3, 17059554952041833, 41, 3, 13, 5, 3, 11, 67, 3, 5, 59307793660132337, 3, 48434635494568207, 557, 3, 17, 7, 3, 79, 5, 3, 59, 149, 3, 5, 56558019573967450, 3, 31, 11, 3, 7, 29, 3, 47, 5, 3, 113, 7, 3, 5, 57870022823477988, 3, 13, 19, 3, 71, 12136490176562840, 3, 34805463564243984, 5, 3, 7, 53, 3, 5, 13, 3, 34839371369459490, 7, 3, 29, 11, 3, 269, 5, 3, 17, 46916605802990206, 3, 5, 43, 3, 7, 313, 3, 36847837150043409]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48742 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48742 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 389937≤d) (hi : d<390961) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48742+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
