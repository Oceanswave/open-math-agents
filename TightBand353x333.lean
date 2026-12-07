import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x333 : List ℕ := [5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x333 : band asFor353 middle353 333 candidate353x333=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x333 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2665≤d) (hi : d<2953) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x333 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<333+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
