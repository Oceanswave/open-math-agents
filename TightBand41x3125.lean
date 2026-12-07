import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3125 : List ℕ := [23, 89, 3, 5, 14892203029888, 3, 37, 989595990404, 3, 5160292807522, 7, 3, 9142934764346, 5, 3, 7660267630023, 13, 3, 5, 5666175911071, 3, 1864173770100, 17, 3, 7, 11, 3, 151, 5, 3, 43, 7, 3, 5, 127, 3, 11, 41, 3, 17, 3554427164799, 3, 13, 5, 3, 7, 23, 3, 5, 67, 3, 153927213011, 7, 3, 29, 13, 3, 15485645160996, 5, 3, 83, 71, 3, 5, 31, 3, 7, 4847228229648, 3, 11, 4189555858768, 3, 4338506153153, 5, 3, 2184119219868, 6016585389529, 3, 5, 8416697138647, 3, 13, 4041232342183, 3, 971952535164, 61, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 73, 149, 3, 7527950653669, 6856632699712, 3, 11, 5, 3, 41531928761, 5787974226035, 3, 5, 13916861929605, 3, 10429196410111, 19, 3, 1857308065950, 7, 3, 37, 5, 3, 13, 1797192497452, 3, 5, 11, 3, 31, 13564296623800]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3125 : band asFor41 middle41 3125 candidate41x3125=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3125 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 25001≤d) (hi : d<26025) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3125 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3125+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
