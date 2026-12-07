import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x257 : List ℕ := [11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x257 : band asFor577 middle577 257 candidate577x257=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x257 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2057≤d) (hi : d<2241) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x257 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<257+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
