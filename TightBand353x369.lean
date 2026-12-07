import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x369 : List ℕ := [2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x369 : band asFor353 middle353 369 candidate353x369=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x369 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2953≤d) (hi : d<3241) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x369 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<369+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
