import PrimitiveBoxEulerProduct
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology
noncomputable section

theorem positive_coprime_density:Tendsto (pairFraction primitivePositive) atTop (𝓝 (6/Real.pi^2)):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  have eps:0<ε/4:=by positivity
  obtain ⟨B₀,large⟩:=Metric.tendsto_atTop.mp primitive_partial_limit (ε/4) eps
  obtain ⟨b,far⟩:=exists_nat_gt (4/ε)
  let B:=max 1 (max b B₀)
  have bp:0<B:=by dsimp [B];omega
  have br:0<(B:ℝ):=by exact_mod_cast bp
  have frac:1/(B:ℝ)<ε/4:=by
    have h:(b:ℝ) ≤ B:=by exact_mod_cast (show b ≤ B by dsimp [B];omega)
    have ord:4<(B:ℝ)*ε:=(div_lt_iff₀ ep).mp (far.trans_le h)
    apply (div_lt_iff₀ br).mpr;nlinarith only [ord]
  have base:=large B (by dsimp [B];omega)
  obtain ⟨H₀,test⟩:=Metric.tendsto_atTop.mp (primitive_truncation_limit B) (ε/4) eps
  refine ⟨max H₀ 1,?_⟩
  intro H late
  have hit:=test H (by omega)
  have approx:=truncated_error bp (by omega : 0<H) (fun _ _=>True) (truncatedPrimitive B)
    (fun x y c _=>coprime_truncated c B) (fun _ _ h=>⟨h,trivial⟩)
  have tru:shiftedHit (fun _ _=>True)=primitivePositive:=by funext x y;simp [shiftedHit]
  rw [tru] at approx
  rw [Real.dist_eq,abs_lt] at base hit ⊢
  constructor <;> linarith only [base.1,base.2,hit.1,hit.2,approx.1,approx.2,frac,ep]

theorem coprime_of_quartic_squarefree {x y:ℕ} (h:quarticSquarefree x y):x.Coprime y:=by
  by_contra bad
  obtain ⟨p,hp,dv⟩:=Nat.exists_prime_and_dvd (show x.gcd y≠1 from bad)
  have px:=dv.trans (Nat.gcd_dvd_left x y)
  have py:=dv.trans (Nat.gcd_dvd_right x y)
  have divides (z:ℕ) (hit:p∣z):p*p∣z^4:=by
    rw [←sq];exact (pow_dvd_pow p (by decide : 2 ≤ 4)).trans (pow_dvd_pow_of_dvd hit 4)
  exact Nat.squarefree_iff_prime_squarefree.mp h p hp (dvd_add (divides x px) (divides y py))

theorem positive_squarefree_quartic_density:
    Tendsto (pairFraction (posShift quarticSquarefree)) atTop (𝓝 ((6/Real.pi^2)*quarticSquarefreeDensity)):=by
  have lim:=positive_coprime_density.mul primitive_squarefree_quartic_density
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with H fit
  have hp:0<(H:ℝ):=by exact_mod_cast (by omega : 0<H)
  have pop:0<(Nat.card (Census H primitivePositive):ℝ):=by nlinarith only [primitive_box_lower H,sq_pos_of_pos hp]
  have eq:shiftedHit quarticSquarefree=posShift quarticSquarefree:=by
    funext a b
    apply propext
    exact ⟨fun h=>h.2,fun h=>⟨coprime_of_quartic_squarefree h,h⟩⟩
  change pairFraction primitivePositive H*conditionalFraction quarticSquarefree H=pairFraction (posShift quarticSquarefree) H
  unfold conditionalFraction pairFraction
  rw [eq];field_simp [pop.ne',hp.ne']

#print axioms positive_coprime_density
#print axioms coprime_of_quartic_squarefree
#print axioms positive_squarefree_quartic_density
end
end PowerfulEuclid.EqualityCase

