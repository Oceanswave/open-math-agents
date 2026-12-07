import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 5, 3, 75628957061684773, 19, 3, 5, 17, 3, 257, 76013080653860719, 3, 7, 131, 3, 113, 5, 3, 59, 7, 3, 5, 11, 3, 17, 1082950846904280, 3, 313, 43, 3, 167, 5, 3, 7, 13, 3, 5, 341530299011208, 3, 21506187304645542, 7, 3, 19, 23, 3, 239, 5, 3, 25159531004864344, 229, 3, 5, 13494664255269319, 3, 7, 11, 3, 59855976257044172, 17, 3, 13, 5, 3, 31, 149, 3, 5, 139, 3, 29, 47, 3, 21644126847631347, 13, 3, 7, 5, 3, 16138134278185753, 653, 3, 5, 7, 3, 251, 199, 3, 421, 11, 3, 71, 5, 3, 79, 31, 3, 5, 52253992413835059, 3, 11, 89, 3, 127, 7, 3, 181, 5, 3, 30626028086838313, 17, 3, 5, 13, 3, 43, 75999285843842877, 3, 7, 19, 3, 31561411875093674, 5, 3, 7699333597180156, 7, 3, 5, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53222 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53222 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 425777≤d) (hi : d<426801) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53222+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
