import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x252 : List ℕ := [6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x252 : band asFor641 middle641 252 candidate641x252=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x252 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2017≤d) (hi : d<2169) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x252 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<252+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
