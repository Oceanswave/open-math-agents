import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x36 : List ℕ := [17, 3, 5, 17624592, 3, 7, 35979553, 3, 12280447, 19, 3, 13, 5, 3, 37850836, 61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x36 : band asFor281 middle281 36 candidate281x36=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x36 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 289≤d) (hi : d<657) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x36 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<36+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
