import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [12921936834086039, 3, 7, 28294399836186566, 3, 13, 5, 3, 181, 7, 3, 5, 31, 3, 283, 2013996462072725, 3, 41, 13, 3, 11, 5, 3, 7, 23, 3, 5, 59, 3, 19, 7, 3, 52661149689986445, 37, 3, 541, 5, 3, 29, 61, 3, 5, 11, 3, 7, 50389560004404252, 3, 17, 19, 3, 43239434782360364, 5, 3, 11, 22314399412936055, 3, 5, 13, 3, 7525276301284047, 7215639102852774, 3, 641, 389, 3, 7, 5, 3, 9042875127746741, 22327684842199832, 3, 5, 7, 3, 31, 11, 3, 8689451363777418, 70629152791144498, 3, 439, 5, 3, 13, 179, 3, 5, 157, 3, 71, 71948151096229767, 3, 653, 7, 3, 74236601592172608, 5, 3, 17, 41, 3, 5, 349, 3, 31666274613323839, 19, 3, 7, 11, 3, 9800963342440731, 5, 3, 61934760264642597, 7, 3, 5, 46223406086735615, 3, 11, 62775502116063605, 3, 13, 63474137941190378, 3, 29, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53862 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53862 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 430897≤d) (hi : d<431921) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53862+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
