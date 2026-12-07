import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 93109086071451340, 3, 5, 9286244730792778, 3, 149, 7, 3, 13, 11, 3, 103051534650732563, 5, 3, 109, 44045814125041967, 3, 5, 5280603171580541, 3, 7, 13, 3, 17, 29, 3, 31584114988512651, 5, 3, 43, 7684975426462843, 3, 5, 173, 3, 71, 199, 3, 97, 61464500362763427, 3, 7, 5, 3, 73, 73207180630839002, 3, 5, 7, 3, 23, 63676578471707127, 3, 11, 523, 3, 37, 5, 3, 181, 13, 3, 5, 32811270042427286, 3, 19, 541, 3, 617, 7, 3, 39640652711119989, 5, 3, 17, 11, 3, 5, 79, 3, 95461554177478226, 677, 3, 7, 19, 3, 11, 5, 3, 31, 7, 3, 5, 37, 3, 479, 23, 3, 113, 13, 3, 90485093898093819, 5, 3, 7, 67639953683054480, 3, 5, 11, 3, 68067158916287331, 7, 3, 337, 47, 3, 86043129320139709, 5, 3, 11, 31, 3, 5, 109, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59238 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59238 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 473905≤d) (hi : d<474929) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59238+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
