import AbsoluteWindowMoment
namespace FourthKernel.Moments
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
theorem window_from_word {x off len z pop value E:ℕ} (eq:clippedAt x off len=z)
    (hp:ones len z=pop) (hw:weightedPopulation E len z=value):
    windowMoment E x off len=off*pop+value:=by
  unfold windowMoment populationAt;rw [eq,hp,hw]
theorem population_from_word {x off len z pop:ℕ} (eq:clippedAt x off len=z) (hp:ones len z=pop):
    populationAt x off len=pop:=by unfold populationAt;rw [eq,hp]
theorem start_last {j k b s w E:ℕ}:
    windowMoment E (lastPart j k b s w) 0 w=weightedPopulation E w (lastPart j k b s w):=
  window_start (x:=lastPart j k b s w) (by unfold lastPart;exact cap_fit _ _)
theorem combine_window {x off a b k e g u v:ℕ} (fit:a+b≤2^k) (fa:a≤2^e) (fb:b≤2^g) (cap:a+b<4294967295)
    (left:windowMoment e x off a=u) (right:windowMoment g x (off+a) b=v):
    windowMoment k x off (a+b)=u+v:=
  (window_join fit fa fb cap).trans (congrArg₂ (·+·) left right)
theorem recover_last {j k b s w E val:ℕ} (given:windowMoment E (lastPart j k b s w) 0 w=val):
    weightedPopulation E w (lastPart j k b s w)=val:=start_last.symm.trans given
end FourthKernel.Moments

