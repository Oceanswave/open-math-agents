import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x4277 : List ℕ := [22868864740657, 5, 3, 97, 29, 3, 5, 28325115942479, 3, 17, 33450655469508, 3, 16951932243990, 7, 3, 12977929721657, 5, 3, 14902951776003, 20842966914740, 3, 5, 163, 3, 19, 127, 3, 7, 11, 3, 37882113832057, 5, 3, 29, 7, 3, 5, 9950733066548, 3, 11, 30994331815637, 3, 109, 17, 3, 71, 5, 3, 7, 53, 3, 5, 59, 3, 4406478807618, 7, 3, 1516160455199, 79, 3, 13, 5, 3, 17088978576881, 14093624188109, 3, 5, 23, 3, 7, 83, 3, 11, 13, 3, 37, 5, 3, 9018266900879, 21520061965060, 3, 5, 43, 3, 139, 546329111456, 3, 32708464976, 47, 3, 7, 5, 3, 15613212826519, 11, 3, 5, 7, 3, 13, 19, 3, 53, 67, 3, 11, 5, 3, 4581455384715, 10114196440018, 3, 5, 13, 3, 19140613947905, 41, 3, 25973227036019, 7, 3, 29, 5, 3, 1498930741901, 137, 3, 5, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x4277 : band asFor41 middle41 4277 candidate41x4277=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x4277 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 34217≤d) (hi : d<35241) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x4277 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<4277+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
