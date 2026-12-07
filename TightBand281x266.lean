import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x266 : List ℕ := [8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x266 : band asFor281 middle281 266 candidate281x266=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x266 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2129≤d) (hi : d<2497) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x266 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<266+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
