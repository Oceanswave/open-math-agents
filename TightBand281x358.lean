import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x358 : List ℕ := [3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x358 : band asFor281 middle281 358 candidate281x358=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x358 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2865≤d) (hi : d<3233) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x358 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<358+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
