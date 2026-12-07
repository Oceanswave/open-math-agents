import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1880 : List ℕ := [13, 101, 3, 5, 2969414118429, 3, 79, 31, 3, 7, 751306920421, 3, 2309005158840, 5, 3, 1920922600123, 7, 3, 5, 2269793729117, 3, 67, 500576010870, 3, 2396353920890, 3243036224168, 3, 11, 5, 3, 7, 2859303588389, 3, 5, 3200545822958, 3, 529186298233, 7, 3, 13, 2871895661603, 3, 1504317861287, 5, 3, 2119704324430, 19, 3, 5, 11, 3, 7, 13, 3, 3181446318592, 113, 3, 2111016289138, 5, 3, 11, 53, 3, 5, 103, 3, 3380651092345, 37, 3, 31, 3731407709577, 3, 7, 5, 3, 433811856570, 359820165436, 3, 5, 7, 3, 29, 11, 3, 19, 79, 3, 2736835628901, 5, 3, 912490246578, 13, 3, 5, 17, 3, 2688620060029, 657363419762, 3, 71, 7, 3, 101, 5, 3, 2138704187842, 3770730158808, 3, 5, 1362409670720, 3, 17, 1951948879189, 3, 7, 11, 3, 13, 5, 3, 2298639038850, 7, 3, 5, 1455892161343, 3, 11, 1881431960952]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1880 : band asFor89 middle89 1880 candidate89x1880=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1880 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 15041≤d) (hi : d<16065) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1880 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1880+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
