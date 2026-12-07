import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x2741 : List ℕ := [6679112470654, 761446178669, 3, 29, 10246278442402, 3, 8107606506101, 5, 3, 7, 13, 3, 5, 11, 3, 17, 7, 3, 3055055599411, 71, 3, 19, 5, 3, 11, 6828031797098, 3, 5, 5228821734619, 3, 7, 67, 3, 6029002991735, 149, 3, 13, 5, 3, 23, 19, 3, 5, 9176995945903, 3, 31, 11, 3, 53, 13, 3, 7, 5, 3, 59, 3715870978963, 3, 5, 7, 3, 2999056240487, 29, 3, 10488186098745, 2565394187090, 3, 17, 5, 3, 7192701844140, 43, 3, 5, 47, 3, 13, 31, 3, 19, 7, 3, 107, 5, 3, 97, 23, 3, 5, 13, 3, 11, 139, 3, 7, 37, 3, 2134679808900, 5, 3, 6249991700712, 7, 3, 5, 61, 3, 4445929631904, 4358525227482, 3, 23, 151, 3, 11306680676553, 5, 3, 7, 73, 3, 5, 89, 3, 47, 7, 3, 11, 5867941623590, 3, 7510397893074, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x2741 : band asFor41 middle41 2741 candidate41x2741=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x2741 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 21929≤d) (hi : d<22953) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x2741 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2741+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
