import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x376 : List ℕ := [3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x376 : band asFor313 middle313 376 candidate313x376=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x376 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3009≤d) (hi : d<3345) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x376 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<376+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
