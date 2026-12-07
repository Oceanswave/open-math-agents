import TightSetup193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate193x793 : List ℕ := [3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108, 157299219744, 3, 5, 63456883695, 3, 93208152653, 116742003219, 3, 19, 7, 3, 13, 5, 3, 29, 61, 3, 5, 243176074272, 3, 130125527801, 37, 3, 7, 11, 3, 61210535187, 5, 3, 208153264805, 7, 3, 5, 41476557705, 3, 11, 17, 3, 205113965196, 190985967709, 3, 25510350213, 5, 3, 7, 83, 3, 5, 31, 3, 13, 7, 3, 17, 313903511128, 3, 114654961844, 5, 3, 197040236061, 43, 3, 5, 13, 3, 7, 109071918459, 3, 11, 73, 3, 47, 5, 3, 150452056594, 248185220415, 3, 5, 23, 3, 67, 156801690284, 3, 50191583865, 19, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 37, 107445803507, 3, 71, 245608480659, 3, 11, 5, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass193x793 : band asFor193 middle193 793 candidate193x793=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule193x793 {a d : ℕ} (ac : a<193) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 6345≤d) (hi : d<7369) (big : 4578170<a*193*d) (mod : (a*193*d)%16=1) : Excludes (a*193*d) (a*193*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup193 ac ap am
  apply at_band pass193x793 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<793+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
