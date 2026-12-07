import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x2111 : List ℕ := [1194852921572, 61, 3, 13, 4575092912563, 3, 2825679704604, 5, 3, 7, 71, 3, 5, 1653197279461, 3, 73, 7, 3, 2793496083553, 4348219973629, 3, 37, 5, 3, 19, 23, 3, 5, 109, 3, 7, 971384660326, 3, 17, 131, 3, 89, 5, 3, 103, 2664219825594, 3, 5, 19, 3, 47, 4244598560668, 3, 23, 11, 3, 7, 5, 3, 2235571099610, 13, 3, 5, 7, 3, 11, 1158747428626, 3, 495973788296, 381967007090, 3, 3380414371203, 5, 3, 107, 2835523422027, 3, 5, 101, 3, 453406541773, 1098598343585, 3, 83, 7, 3, 13, 5, 3, 17, 3965648147344, 3, 5, 73, 3, 4592183586325, 79, 3, 7, 13, 3, 138415239720, 5, 3, 4438368765417, 7, 3, 5, 5054344366375, 3, 1952086371607, 4194334510779, 3, 41, 16348320788, 3, 29, 5, 3, 7, 11, 3, 5, 17, 3, 13, 7, 3, 61, 2552754303451, 3, 11, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x2111 : band asFor73 middle73 2111 candidate73x2111=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x2111 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 16889≤d) (hi : d<17913) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x2111 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2111+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
