import PrimitiveSquarefreeQuartics
namespace PowerfulEuclid.EqualityCase
open Finset Filter
open scoped Topology
noncomputable section

theorem square_factor_loss {p:ℕ} (hp:p.Prime):1-squareLocalFactor p ≤ 4*((1:ℝ)/(p:ℝ)^2):=by
  have pos:0<(p:ℝ):=by exact_mod_cast hp.pos
  by_cases split:p%8=1
  · simp only [squareLocalFactor,if_pos split,sub_sub_cancel]
    rw [show 4*((1:ℝ)/(p:ℝ)^2)=4/(p:ℝ)^2 by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  · simp only [squareLocalFactor,if_neg split,sub_self];positivity

theorem square_partial_difference {A B:ℕ} (ap:0<A) (le_:A ≤ B):
    squarePartial A-squarePartial B ≤ 4/(A:ℝ):=by
  let S:=B.primesLE \ A.primesLE
  have sub:A.primesLE⊆B.primesLE:=fun p h=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h).1.trans le_,(Nat.mem_primesLE.mp h).2⟩
  have split:squarePartial B=(∏p∈S,squareLocalFactor p)*squarePartial A:=by
    exact (prod_sdiff sub).symm
  have in_ (p:ℕ) (m:p∈S):A<p ∧ p ≤ B ∧ p.Prime:=by
    obtain ⟨b,a⟩:=mem_sdiff.mp m
    have h:=Nat.mem_primesLE.mp b
    exact ⟨by by_contra! low;exact a (Nat.mem_primesLE.mpr ⟨low,h.2⟩),h⟩
  have loss:=product_loss_bound S squareLocalFactor (fun p h=>square_factor_bounds (in_ p h).2.2)
  have sum_:=sum_le_sum (fun p (h:p∈S)=>square_factor_loss (in_ p h).2.2)
  rw [←mul_sum] at sum_
  have tail:=large_reciprocal_squares S A B ap (fun p h=>⟨(in_ p h).1,(in_ p h).2.1⟩)
  have bound:1-∏p∈S,squareLocalFactor p ≤ 4/(A:ℝ):=by
    rw [show 4/(A:ℝ)=4*(1/(A:ℝ)) by ring]
    linarith only [loss,sum_,tail]
  have upper:squarePartial A ≤ 1:=prod_le_one (fun p m=>(square_factor_bounds (Nat.mem_primesLE.mp m).2).1)
    (fun p m=>(square_factor_bounds (Nat.mem_primesLE.mp m).2).2)
  have pos:0 ≤ 1-∏p∈S,squareLocalFactor p:=sub_nonneg.mpr (prod_le_one
    (fun p m=>(square_factor_bounds (in_ p m).2.2).1) (fun p m=>(square_factor_bounds (in_ p m).2.2).2))
  rw [split]
  nlinarith only [bound,mul_nonneg (sub_nonneg.mpr upper) pos]

theorem density_error_at_cutoff {B:ℕ} (bp:0<B):
    squarePartial B-4/(B:ℝ) ≤ quarticSquarefreeDensity ∧ quarticSquarefreeDensity ≤ squarePartial B:=by
  refine ⟨le_ciInf (fun K=>?_),
    ciInf_le ⟨3/4,by rintro _ ⟨k,rfl⟩;exact partial_square_lower k⟩ B⟩
  by_cases h:B ≤ K
  · linarith only [square_partial_difference bp h]
  · have bigger:=partial_square_antitone (by omega : K ≤ B)
    exact (sub_le_self _ (by positivity)).trans bigger

#print axioms primitive_squarefree_quartic_density
#print axioms square_density_lower
#print axioms density_error_at_cutoff
end
end PowerfulEuclid.EqualityCase

