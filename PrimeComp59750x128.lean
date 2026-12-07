import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [10056059734266774, 7, 3, 5, 101, 3, 11, 17, 3, 191, 389, 3, 19, 5, 3, 7, 98573928171779428, 3, 5, 13, 3, 27553162711893449, 7, 3, 17, 367, 3, 151, 5, 3, 108141689646705401, 19, 3, 5, 67089322680810766, 3, 7, 29, 3, 11, 24724245423257977, 3, 211, 5, 3, 13, 73, 3, 5, 401, 3, 127, 73227906879968915, 3, 22608787477356867, 41521102623675348, 3, 7, 5, 3, 62525654744076982, 11, 3, 5, 7, 3, 29, 53, 3, 19, 23, 3, 11, 5, 3, 17, 31, 3, 5, 43, 3, 653, 251, 3, 13, 7, 3, 85064613886308261, 5, 3, 487, 17633050454282965, 3, 5, 11, 3, 57013002147567493, 13, 3, 7, 58298799928177854, 3, 37, 5, 3, 11, 7, 3, 5, 17, 3, 97, 7792347056866624, 3, 45441319508651487, 41, 3, 18867544389497460, 5, 3, 7, 509, 3, 5, 29, 3, 17, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59750 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59750 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 478001≤d) (hi : d<479025) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59750+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
