import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 22482060552096681, 23, 3, 5, 569, 3, 109, 16821161758229494, 3, 7, 11275249986336223, 3, 31, 5, 3, 29, 7, 3, 5, 149, 3, 157, 19890311923428090, 3, 23, 11, 3, 36408710545005733, 5, 3, 7, 35136639496445584, 3, 5, 79, 3, 11, 7, 3, 43, 3864090677412813, 3, 13, 5, 3, 2086325950746801, 127, 3, 5, 457, 3, 7, 9389957997505979, 3, 131, 13, 3, 27227196376544140, 5, 3, 71, 3845486414561630, 3, 5, 317, 3, 239, 17, 3, 11, 23, 3, 7, 5, 3, 73, 593, 3, 5, 7, 3, 13, 43, 3, 17, 547, 3, 211, 5, 3, 53, 11, 3, 5, 13, 3, 139, 59, 3, 37, 7, 3, 11, 5, 3, 31, 47, 3, 5, 10568982303371656, 3, 10404905628272170, 19, 3, 7, 109, 3, 383, 5, 3, 13, 7, 3, 5, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 43878 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43878 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 351025≤d) (hi : d<352049) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<43878+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
