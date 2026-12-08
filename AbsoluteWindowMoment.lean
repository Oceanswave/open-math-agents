import CrossSliceMoments
namespace FourthKernel.Moments
open PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows

def windowMoment (k x off len:ℕ):ℕ:=off*populationAt x off len+weightedPopulation k len (clippedAt x off len)

theorem window_join {x off a b k e g:ℕ} (fit:a+b≤2^k) (fa:a≤2^e) (fb:b≤2^g) (cap:a+b<4294967295):
    windowMoment k x off (a+b)=windowMoment e x off a+windowMoment g x (off+a) b:=by
  unfold windowMoment
  rw [slice_moment_split fit fa fb cap,population_split x off a b (a+b) (off+a) rfl rfl cap]
  ring

theorem window_start {x k len:ℕ} (fit:x<2^len):windowMoment k x 0 len=weightedPopulation k len x:=by
  have eq:clippedAt x 0 len=x:=by
    simp only [clippedAt,capWord,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,Nat.div_eq_of_lt fit,if_true]
  simp only [windowMoment,zero_mul,zero_add,eq]
#print axioms window_join
#print axioms window_start
end FourthKernel.Moments

