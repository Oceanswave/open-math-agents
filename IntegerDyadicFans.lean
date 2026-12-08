import DyadicFanCoordinates
import FiniteExceptionalWitnesses
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem fan_test_iff (n i:ℕ):dyadicFanTest n i ↔ integerWitness (i+1) (2^n):=by
  let hf:=MinkowskiConstruction.exists_question
  constructor
  · rintro ⟨fit,cop,l,r,fan⟩
    refine ⟨by omega,fit,cop,l,r,(MinkowskiSeparation.MixedGrowth.integer_gap hf (by omega) fit).mpr ?_⟩
    exact (dyadic_fan_gap hf fit).mpr fan
  · rintro ⟨_,fit,cop,l,r,gap⟩
    refine ⟨fit,cop,l,r,(dyadic_fan_gap hf fit).mp ?_⟩
    exact (MinkowskiSeparation.MixedGrowth.integer_gap hf (by omega) fit).mp gap

theorem exceptional_iff_fan {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ↔ ∃ n i:ℕ,dyadicFanTest n i:=by
  rw [dyadic_witness_iff hf]
  constructor
  · rintro ⟨j,n,w⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt w.1)
    exact ⟨n,i,(fan_test_iff n i).mpr w⟩
  · rintro ⟨n,i,w⟩;exact ⟨i+1,n,(fan_test_iff n i).mp w⟩

theorem nine_of_dyadic_fan {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (w:dyadicFanTest n i):
    ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z:=by
  classical
  obtain ⟨x,h,fx,li⟩:=(exceptional_iff_fan hf).mpr ⟨n,i,w⟩
  have good:∀ z∈({x}:Finset ℝ),Exceptional f z:=by simpa using (show Exceptional f x from ⟨h,fx,li⟩)
  simpa using four_per_exceptional hf {x} good

#print axioms fan_test_iff
#print axioms exceptional_iff_fan
#print axioms nine_of_dyadic_fan
end MinkowskiSeparation.MixedGrowth

