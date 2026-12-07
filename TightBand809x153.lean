import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x153 : List ℕ := [5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x153 : band asFor809 middle809 153 candidate809x153=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x153 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1225≤d) (hi : d<1361) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x153 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<153+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
