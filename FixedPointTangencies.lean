import CanonicalCrossingGeometry
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
open MinkowskiSeparation.FareySlopes MinkowskiSeparation.Bisection.FanDecision
open scoped Topology

def hasNine (f:ℝ→ℝ):Prop:=∃ S:Finset ℝ,S.card=9 ∧ ∀ t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t

private theorem nine_reverse {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (la:5/12 < a) (ab:a < b) (ub:b < 3/7) (fa:a < f a) (fb:f b < b):hasNine f:=by
  obtain ⟨x,y,z,x0,xy,yz,zu,fx,fy,fz⟩:=three_lower_of_reversal hf la ab ub fa fb
  exact nine_of_three hf x0 xy yz zu fx fy fz

private theorem seed_open {x:ℝ} (hx:x∈cell 16 27549):5/12 < x ∧ x < 3/7:=by
  obtain ⟨l,r⟩:=mem_cell.mp hx;norm_num [Located] at l r;constructor <;> linarith

theorem sign_law_of_fewer_than_nine {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f):
    (∀ t:ℝ,5/12 < t → t < x → f t ≤ t) ∧ (∀ t:ℝ,x < t → t < 3/7 → t ≤ f t):=by
  obtain ⟨l,r⟩:=seed_open (seed 0 (hx 0))
  constructor
  · intro t tl tx;by_contra! ft
    obtain ⟨a,b,h1,h2,h3,h4,fa,fb⟩:=canonical_both_signs hf fx hx (sub_pos.mpr tx)
    exact few (nine_reverse hf tl (by linarith only [h1]) (h2.trans r) ft fa)
  · intro t xt tr;by_contra! ft
    obtain ⟨a,b,h1,h2,h3,h4,fa,fb⟩:=canonical_both_signs hf fx hx (sub_pos.mpr xt)
    exact few (nine_reverse hf (l.trans h3) (by linarith only [h4]) tr fb ft)

theorem tangent_of_fewer_than_nine {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f) (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):
    (y < x ∧ IsLocalMax (fun t=>f t-t) y) ∨ (x < y ∧ IsLocalMin (fun t=>f t-t) y):=by
  obtain ⟨l,r⟩:=seed_open (lower_seed hf half fy)
  obtain ⟨left_,right_⟩:=sign_law_of_fewer_than_nine hf fx hx few
  rcases lt_or_gt_of_ne ne with lt|gt
  · left;refine ⟨lt,?_⟩
    have near:Ioo (5/12:ℝ) x ∈ 𝓝 y:=Ioo_mem_nhds l lt
    filter_upwards [near] with t ht
    rw [fy,sub_self];exact sub_nonpos.mpr (left_ t ht.1 ht.2)
  · right;refine ⟨gt,?_⟩
    have near:Ioo x (3/7:ℝ) ∈ 𝓝 y:=Ioo_mem_nhds gt r
    filter_upwards [near] with t ht
    rw [fy,sub_self];exact sub_nonneg.mpr (right_ t ht.1 ht.2)

theorem nine_of_differentiable_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (smooth:DifferentiableAt ℝ f y):hasNine f:=by
  by_contra few
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  by_cases same:y=x
  · subst y;exact canonical_nondifferentiable hf fx hx smooth
  · have der:HasDerivAt (fun t=>f t-t) (deriv f y-1) y:=smooth.hasDerivAt.sub (hasDerivAt_id y)
    have zero:deriv f y-1=0:=by
      rcases tangent_of_fewer_than_nine hf fx hx few half fy same with h|h
      · exact h.2.hasDerivAt_eq_zero der
      · exact h.2.hasDerivAt_eq_zero der
    exact no_positive_derivative hf ⟨half.1.le,by linarith [half.2]⟩ (by linarith : 0 < deriv f y) smooth.hasDerivAt

#print axioms sign_law_of_fewer_than_nine
#print axioms tangent_of_fewer_than_nine
#print axioms nine_of_differentiable_fixed
end MinkowskiSeparation.Bisection


