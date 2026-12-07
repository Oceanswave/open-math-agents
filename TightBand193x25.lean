import TightSetup193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate193x25 : List ℕ := [3, 11, 7, 3, 1620736, 470221, 3, 2786458, 5, 3, 1340430, 17, 3, 5, 17624592, 3, 7, 35979553, 3, 12280447, 19, 3, 13, 5, 3, 37850836, 61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass193x25 : band asFor193 middle193 25 candidate193x25=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule193x25 {a d : ℕ} (ac : a<193) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 201≤d) (hi : d<1225) (big : 4578170<a*193*d) (mod : (a*193*d)%16=1) : Excludes (a*193*d) (a*193*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup193 ac ap am
  apply at_band pass193x25 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<25+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
