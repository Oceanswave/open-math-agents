import PositivePeriodicBoxLaw
import PrimitiveSingletonPrimes
namespace PowerfulEuclid.EqualityCase
open Filter Set
open scoped Topology

def truncatedPrimitive (B x y:ℕ):Prop:=∀p:ℕ,p.Prime → p≤B → primitiveAt p x y

theorem coprime_truncated {x y:ℕ} (h:x.Coprime y) (B:ℕ):truncatedPrimitive B x y:=by
  intro p hp _ a
  have dv:=Nat.dvd_gcd a.1 a.2
  rw [show x.gcd y=1 from h] at dv
  exact hp.not_dvd_one dv

theorem fraction_mono {P Q:ℕ→ℕ→Prop} (h:∀x y,P x y→Q x y) (H:ℕ):
    pairFraction P H≤pairFraction Q H:=by
  let emb:Census H P→Census H Q:=fun z=>⟨z.val,h _ _ z.property⟩
  have inj:Function.Injective emb:=fun _ _ eq=>Subtype.ext (congrArg (fun z:Census H Q=>z.val) eq)
  unfold pairFraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective emb inj) (sq_nonneg _)

theorem truncated_error {B H:ℕ} (bp:0<B) (hp:0<H) (P E:ℕ→ℕ→Prop)
    (accept:∀x y,x.Coprime y → P x y → E x y) (filter_:∀x y,E x y → truncatedPrimitive B x y ∧ P x y):
    pairFraction (shiftedHit P) H≤pairFraction (posShift E) H ∧
    pairFraction (posShift E) H≤pairFraction (shiftedHit P) H+1/(B:ℝ):=by
  refine ⟨fraction_mono (fun x y (h:shiftedHit P x y)=>accept _ _ h.1 h.2) H,?_⟩
  let Q:=fun x y:ℕ=>B<(x+1).gcd (y+1)
  have bound:=fraction_cover (P:=posShift E) (Q:=shiftedHit P) (R:=Q) H (fun x y h=>by
    obtain ⟨clean,yes⟩:=filter_ _ _ h
    by_cases c:(x+1).Coprime (y+1)
    · exact Or.inl ⟨c,yes⟩
    · exact Or.inr (large_gcd_of_sieved (Nat.succ_pos _) c clean))
  have err:pairFraction Q H≤1/(B:ℝ):=by
    unfold pairFraction
    apply (div_le_iff₀ (by exact_mod_cast (pow_pos hp 2))).mpr
    exact (gcd_tail_uniform B H bp).trans_eq (by ring)
  exact bound.trans (by linarith)

theorem primitive_sieve_limit (P:ℕ→ℕ→Prop) {r:ℝ} (rp:0≤r) (r1:r≤1)
    (approx_:∀ B:ℕ,0<B → ∃E F:ℕ→ℕ→Prop,
      (∀x y,x.Coprime y → P x y → E x y) ∧
      (∀x y,E x y → truncatedPrimitive B x y ∧ P x y) ∧
      (∀x y,x.Coprime y → F x y) ∧
      (∀x y,F x y → truncatedPrimitive B x y) ∧
      Tendsto (fun H=>pairFraction (posShift E) H-r*pairFraction (posShift F) H) atTop (𝓝 0)):
    Tendsto (conditionalFraction P) atTop (𝓝 r):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨B,large⟩:=exists_nat_gt (16/ε)
  have b:0<(B:ℝ):=(div_pos (by norm_num) ep).trans large
  have bp:0<B:=by exact_mod_cast b
  have tiny:1/(B:ℝ)<ε/16:=by
    apply (div_lt_iff₀ b).mpr
    have mult:16<(B:ℝ)*ε:=(div_lt_iff₀ ep).mp large
    linarith only [mult]
  obtain ⟨E,F,accept,filter_,base,clean,lim⟩:=approx_ B bp
  obtain ⟨N,close⟩:=Metric.tendsto_atTop.mp lim (ε/8) (by positivity)
  refine ⟨max 1 N,fun H largeH=>?_⟩
  have hp:0<H:=by omega
  have approxHit:=truncated_error bp hp P E accept filter_
  have approxBase:=truncated_error bp hp (fun _ _=>True) F (fun x y c _=>base x y c) (fun x y f=>⟨clean x y f,trivial⟩)
  have tru:shiftedHit (fun _ _=>True)=primitivePositive:=by funext x y;simp [shiftedHit]
  rw [tru] at approxBase
  have near:=close H (by omega)
  rw [Real.dist_eq,sub_zero,abs_lt] at near
  obtain ⟨n1,n2⟩:=near
  have weight:=mul_le_mul_of_nonneg_left approxBase.1 rp
  have err:=mul_le_mul_of_nonneg_left approxBase.2 rp
  have small:=mul_le_mul_of_nonneg_right r1 (show 0≤1/(B:ℝ) by positivity)
  rw [mul_add] at err
  let q:=pairFraction primitivePositive H
  have lower:1/4≤q:=by
    apply (le_div_iff₀ (show 0<(H:ℝ)^2 by exact_mod_cast (pow_pos hp 2))).mpr
    linarith only [primitive_box_lower H]
  have pos:0<q:=by linarith only [lower]
  have same:conditionalFraction P H=pairFraction (shiftedHit P) H/q:=by
    dsimp [q,conditionalFraction,pairFraction]
    have h:(H:ℝ)≠0:=by exact_mod_cast hp.ne'
    field_simp [h]
  rw [Real.dist_eq,same,abs_lt]
  have help:=mul_le_mul_of_nonneg_left lower ep.le
  change 1/4 ≤ pairFraction primitivePositive H at lower
  change ε*(1/4)≤ε*pairFraction primitivePositive H at help
  constructor
  · have low:r-ε<pairFraction (shiftedHit P) H/q:=by
      apply (lt_div_iff₀ pos).mpr
      dsimp only [q];rw [sub_mul]
      linarith only [n1,weight,approxHit.2,tiny,help,ep]
    linarith only [low]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ pos).mpr
    dsimp only [q];rw [add_mul]
    linarith only [n2,err,small,approxHit.1,tiny,help,ep]

#print axioms truncated_error
#print axioms primitive_sieve_limit
end PowerfulEuclid.EqualityCase

