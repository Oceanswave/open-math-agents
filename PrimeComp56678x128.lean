import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 173, 3, 277, 467, 3, 19, 7, 3, 11, 5, 3, 43, 347, 3, 5, 41595326987749653, 3, 16434163262585452, 17, 3, 7, 50215883010439426, 3, 29047206194115177, 5, 3, 76942049767086646, 7, 3, 5, 11, 3, 631, 79, 3, 13, 23, 3, 40624883191740369, 5, 3, 7, 59, 3, 5, 101, 3, 31, 7, 3, 73352870538479058, 73, 3, 293, 5, 3, 137, 76785593054135212, 3, 5, 38090300144401316, 3, 7, 11, 3, 37, 73556195769709732, 3, 9701842981038316, 5, 3, 107, 63376531506557086, 3, 5, 33176028321192055, 3, 349, 31, 3, 167, 19, 3, 7, 5, 3, 17, 13, 3, 5, 7, 3, 29, 131, 3, 67, 11, 3, 433, 5, 3, 59, 37, 3, 5, 23, 3, 11, 1948170040333553, 3, 23078969949689314, 7, 3, 13, 5, 3, 55459185486952611, 53, 3, 5, 17, 3, 67063481509977602, 66266504257067386, 3, 7, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56678 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56678 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 453425≤d) (hi : d<454449) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56678+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
