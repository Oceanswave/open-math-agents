import QuarticSquarefreeLocal
namespace PowerfulEuclid.EqualityCase
open Filter Finset Set
open scoped Topology
noncomputable section

def squarePartial (B:ℕ):ℝ:=∏p∈B.primesLE,squareLocalFactor p
def quarticSquarefreeDensity:ℝ:=⨅B:ℕ,squarePartial B

theorem square_factor_bounds {p:ℕ} (hp:p.Prime):
    0 ≤ squareLocalFactor p ∧ squareLocalFactor p ≤ 1:=by
  by_cases s:p%8=1
  · have l:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
    have den:0<(p:ℝ)*(p+1):=by positivity
    have cap:4/((p:ℝ)*(p+1)) ≤ 1:=(div_le_one den).mpr (by nlinarith only [sq_nonneg ((p:ℝ)-2),l])
    simp only [squareLocalFactor,if_pos s]
    exact ⟨by linarith only [cap],sub_le_self _ (by positivity)⟩
  · simp [squareLocalFactor,s]

theorem partial_square_antitone:Antitone squarePartial:=by
  intro A B fit
  apply prod_le_prod_of_subset_of_le_one (fun p h=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h).1.trans fit,(Nat.mem_primesLE.mp h).2⟩)
  · exact fun p h=>(square_factor_bounds (Nat.mem_primesLE.mp h).2).1
  · exact fun p h _=>(square_factor_bounds (Nat.mem_primesLE.mp h).2).2

theorem product_loss_bound (s:Finset ℕ) (f:ℕ→ℝ) (bound:∀p∈s,0 ≤ f p ∧ f p ≤ 1):
    1-∏p∈s,f p ≤ ∑p∈s,(1-f p):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert p s absent ih=>
    have hs:∀q∈s,0 ≤ f q ∧ f q ≤ 1:=fun q h=>bound q (mem_insert_of_mem h)
    have h:=ih hs
    have a:=bound p (mem_insert_self _ _)
    have b:=prod_le_one (fun q m=>(hs q m).1) (fun q m=>(hs q m).2)
    rw [prod_insert absent,sum_insert absent]
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b)]

theorem partial_square_lower (B:ℕ):3/4 ≤ squarePartial B:=by
  let S:=B.primesLE.filter (fun p=>16<p)
  have small:∀p:Fin 17,p.val.Prime → p.val%8≠1:=by decide
  have rem:∑p∈B.primesLE,(1-squareLocalFactor p)=∑p∈S,(1-squareLocalFactor p):=by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro p m no
    have cut:p ≤ 16:=by by_contra! above;exact no (mem_filter.mpr ⟨m,above⟩)
    simp [squareLocalFactor,small ⟨p,by omega⟩ (Nat.mem_primesLE.mp m).2]
  have each (p:ℕ) (mem:p∈S):1-squareLocalFactor p ≤ 4*((1:ℝ)/(p:ℝ)^2):=by
    have pp:0<(p:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp mem).1).2.pos
    by_cases s:p%8=1
    · simp only [squareLocalFactor,if_pos s,sub_sub_cancel]
      rw [show 4*((1:ℝ)/(p:ℝ)^2)=4/(p:ℝ)^2 by ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    · simp only [squareLocalFactor,if_neg s,sub_self];positivity
  have total:=large_reciprocal_squares S 16 B (by decide) (fun p h=>⟨(mem_filter.mp h).2,(Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩)
  have sum_:=sum_le_sum each
  rw [←mul_sum] at sum_
  have loss:=product_loss_bound B.primesLE squareLocalFactor (fun p h=>square_factor_bounds (Nat.mem_primesLE.mp h).2)
  rw [rem] at loss
  change 3/4 ≤ ∏p∈B.primesLE,squareLocalFactor p
  norm_num only [Nat.cast_ofNat] at total
  linarith only [sum_,total,loss]

theorem square_partial_limit:Tendsto squarePartial atTop (𝓝 quarticSquarefreeDensity):=
  tendsto_atTop_ciInf partial_square_antitone ⟨3/4,by rintro _ ⟨B,rfl⟩;exact partial_square_lower B⟩

theorem square_density_lower:3/4 ≤ quarticSquarefreeDensity:=
  le_ciInf partial_square_lower

#print axioms partial_square_lower
#print axioms square_partial_limit
#print axioms square_density_lower
end
end PowerfulEuclid.EqualityCase

