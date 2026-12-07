import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x1855 : List ℕ := [3, 31, 83, 3, 107, 23, 3, 2964651556611, 5, 3, 43, 161533028200, 3, 5, 19, 3, 2440673673952, 17, 3, 11, 7, 3, 738474570195, 5, 3, 13, 101, 3, 5, 2969414118429, 3, 79, 31, 3, 7, 751306920421, 3, 2309005158840, 5, 3, 1920922600123, 7, 3, 5, 2269793729117, 3, 67, 500576010870, 3, 2396353920890, 3243036224168, 3, 11, 5, 3, 7, 2859303588389, 3, 5, 3200545822958, 3, 529186298233, 7, 3, 13, 2871895661603, 3, 1504317861287, 5, 3, 2119704324430, 19, 3, 5, 11, 3, 7, 13, 3, 3181446318592, 113, 3, 2111016289138, 5, 3, 11, 53, 3, 5, 103, 3, 3380651092345, 37, 3, 31, 3731407709577, 3, 7, 5, 3, 433811856570, 359820165436, 3, 5, 7, 3, 29, 11, 3, 19, 79, 3, 2736835628901, 5, 3, 912490246578, 13, 3, 5, 17, 3, 2688620060029, 657363419762, 3, 71, 7, 3, 101]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x1855 : band asFor73 middle73 1855 candidate73x1855=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x1855 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 14841≤d) (hi : d<15865) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x1855 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1855+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
