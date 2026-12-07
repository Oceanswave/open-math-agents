import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x4149 : List ℕ := [19, 3, 11, 59, 3, 167, 13, 3, 7, 5, 3, 23, 18960948082010, 3, 5, 7, 3, 22560605958970, 17, 3, 24067256964597, 73, 3, 33041355059779, 5, 3, 127, 11218098570273, 3, 5, 67, 3, 13, 17819995022886, 3, 11, 7, 3, 19, 5, 3, 21812790275049, 18941367139218, 3, 5, 13, 3, 19248893919155, 26887093219287, 3, 7, 24545424802402, 3, 36360435044439, 5, 3, 12506949731451, 7, 3, 5, 151, 3, 59, 31, 3, 10470767050112, 38137313129994, 3, 11, 5, 3, 7, 32258792599802, 3, 5, 47, 3, 29431594893900, 7, 3, 23, 43, 3, 14554818347937, 5, 3, 17, 11663084458210, 3, 5, 11, 3, 7, 15880407989427, 3, 19, 2720717541973, 3, 61, 5, 3, 11, 71, 3, 5, 27215021611805, 3, 79, 8715873827009, 3, 13, 173, 3, 7, 5, 3, 149, 24932179547167, 3, 5, 7, 3, 47, 11, 3, 31, 23, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x4149 : band asFor41 middle41 4149 candidate41x4149=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x4149 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 33193≤d) (hi : d<34217) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x4149 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<4149+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
