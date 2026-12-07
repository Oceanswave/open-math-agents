import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x372 : List ℕ := [13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x372 : band asFor409 middle409 372 candidate409x372=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x372 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2977≤d) (hi : d<3233) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x372 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<372+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
