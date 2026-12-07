import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x4021 : List ℕ := [3, 23, 5, 3, 13, 31, 3, 5, 24572872719915, 3, 7, 28340407339078, 3, 59, 19, 3, 30452322758731, 5, 3, 45924160930, 11, 3, 5, 10545394763197, 3, 12118567672872, 19594786669558, 3, 29, 11712644256979, 3, 7, 5, 3, 31715263978038, 37, 3, 5, 7, 3, 53, 24592025851866, 3, 13, 17, 3, 29425307015225, 5, 3, 11732388378432, 24663977229285, 3, 5, 11, 3, 14993638684666, 13, 3, 12137316155230, 7, 3, 17, 5, 3, 11, 97, 3, 5, 34317364726961, 3, 23, 19, 3, 7, 181, 3, 73, 5, 3, 15281142763079, 7, 3, 5, 24091934087317, 3, 107, 11, 3, 71, 131, 3, 67, 5, 3, 7, 13, 3, 5, 31, 3, 33717436942707, 7, 3, 21709405095094, 61, 3, 137, 5, 3, 19, 24082881465892, 3, 5, 28150436515927, 3, 7, 23, 3, 3366499739915, 11, 3, 13, 5, 3, 27975910239931, 41, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x4021 : band asFor41 middle41 4021 candidate41x4021=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x4021 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 32169≤d) (hi : d<33193) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x4021 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<4021+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
