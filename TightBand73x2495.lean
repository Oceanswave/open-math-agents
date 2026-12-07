import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x2495 : List ℕ := [5916523756726, 19, 3, 5, 5488406171054, 3, 11, 37, 3, 13, 7, 3, 31, 5, 3, 43, 517605267889, 3, 5, 4235962605786, 3, 5206207374208, 13, 3, 7, 249694645507, 3, 3774704398093, 5, 3, 3403065634768, 7, 3, 5, 4821036333230, 3, 7379067306170, 47, 3, 11, 17, 3, 698084577496, 5, 3, 7, 29, 3, 5, 7652289743833, 3, 8312670122437, 7, 3, 3276116963996, 23, 3, 17, 5, 3, 98029101022, 11, 3, 5, 59, 3, 7, 103, 3, 73, 1812497277973, 3, 11, 5, 3, 29, 67, 3, 5, 5400416515912, 3, 37, 53, 3, 47, 6087139052168, 3, 7, 5, 3, 2787627467095, 17, 3, 5, 7, 3, 19, 89, 3, 2694543092902, 13, 3, 79, 5, 3, 11, 1400706854405, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x2495 : band asFor73 middle73 2495 candidate73x2495=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x2495 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 19961≤d) (hi : d<20833) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x2495 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2495+109
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
