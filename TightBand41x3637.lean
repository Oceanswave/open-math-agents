import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3637 : List ℕ := [3, 5, 7, 3, 15815004961740, 19579325911295, 3, 10720619276196, 11, 3, 163, 5, 3, 23614856135276, 16865025052481, 3, 5, 23, 3, 11, 17, 3, 73, 7, 3, 5265352076753, 5, 3, 109, 139, 3, 5, 149, 3, 43, 29, 3, 7, 5381617779365, 3, 23, 5, 3, 59, 7, 3, 5, 18077690611142, 3, 37, 13, 3, 11, 53, 3, 22271019523785, 5, 3, 7, 14509289665212, 3, 5, 101, 3, 29, 7, 3, 19680102744683, 19021227482281, 3, 47, 5, 3, 67, 11, 3, 5, 43, 3, 7, 131, 3, 16510745409662, 21020415533835, 3, 11, 5, 3, 17, 13, 3, 5, 15738957003047, 3, 19, 73, 3, 14607308401371, 14273093229577, 3, 7, 5, 3, 11202944198539, 173, 3, 5, 7, 3, 23, 31, 3, 89, 19, 3, 13, 5, 3, 11, 151, 3, 5, 17, 3, 18476407905488, 10664032433008, 3, 25759799974917]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3637 : band asFor41 middle41 3637 candidate41x3637=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3637 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 29097≤d) (hi : d<30121) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3637 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3637+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
