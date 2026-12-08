import QuestionImageHeight
import CanonicalIrrationality
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh

def ExponentAtMostTwo (x:ℝ):Prop:=∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q≤r.den →
  1/(r.den:ℝ)^(2+ε)≤|x-(r:ℝ)|

private theorem polynomial_inverse (C:ℕ) (ε:ℝ) (ep:0<ε):∃ k Q:ℕ,∀ q≥Q,
    ∃ t:ℕ,0<t ∧ q<t^k ∧ (C^k*t+1:ℕ)≤(q:ℝ)^ε:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (2/ε)
  have pk:0<(k:ℝ):=(div_pos (by norm_num) ep).trans hk
  have kn:k≠0:=by exact_mod_cast pk.ne'
  have e:(k:ℝ)⁻¹*2 ≤ ε:=by
    have large:2<(k:ℝ)*ε:=(div_lt_iff₀ ep).mp hk
    rw [inv_mul_eq_div];exact (div_le_iff₀ pk).mpr (by linarith)
  let D:=2*C^k+1
  refine ⟨k,D^k,?_⟩
  intro q big
  have Dp:0<D:=by dsimp only [D];omega
  have qp:0<q:=(Nat.pow_pos Dp).trans_le big
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  let u:ℝ:=(q:ℝ)^(k:ℝ)⁻¹
  have du:(D:ℝ)≤u:=(Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) qr.le pk).mpr (by
    rw [Real.rpow_natCast];exact_mod_cast big)
  have ub:1≤u:=le_trans (by exact_mod_cast Dp : (1:ℝ)≤D) du
  let t:=⌊u⌋₊+1
  have gt:u<(t:ℝ):=by simp only [t,Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one u
  have cap:(t:ℝ)≤u+1:=by simp only [t,Nat.cast_add,Nat.cast_one];gcongr;exact Nat.floor_le (by linarith)
  refine ⟨t,by dsimp only [t];omega,?_,?_⟩
  · have po:=pow_lt_pow_left₀ gt (by linarith : 0≤u) kn
    have uq:u^k=(q:ℝ):=Real.rpow_inv_natCast_pow qr.le kn
    rw [uq] at po;exact_mod_cast po
  · have cv:((C^k:ℕ):ℝ)≥0:=Nat.cast_nonneg _
    have t2:(t:ℝ)≤2*u:=by linarith
    have scale:=mul_le_mul_of_nonneg_left t2 cv
    have Sq:=mul_le_mul_of_nonneg_right du (by linarith : 0≤u)
    have Dcast:(D:ℝ)=2*((C^k:ℕ):ℝ)+1:=by simp [D]
    rw [Dcast] at Sq
    have final_:u^2≤(q:ℝ)^ε:=by
      change ((q:ℝ)^(k:ℝ)⁻¹)^2≤_
      rw [←Real.rpow_mul_natCast qr.le];apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast qp) (by norm_cast)
    apply le_trans _ final_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith only [Sq,scale,ub]

theorem inverse_exponent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (inside:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (finite:¬DyadicLiouville (f x)):
    ExponentAtMostTwo x:=by
  obtain ⟨C,_,law⟩:=inverse_height hf hx inside nd finite
  intro ε ep
  obtain ⟨k,Q,choose⟩:=polynomial_inverse C ε ep
  refine ⟨Q,?_⟩
  intro r rq
  let q:=r.den
  have qp:0<q:=r.den_pos
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  obtain ⟨t,tp,tk,small⟩:=choose q rq
  let p:=r.num.toNat
  have near:|x-(p:ℝ)/q|≤|x-(r:ℝ)|:=by
    by_cases pos:0≤r.num
    · have eq:(p:ℝ)=(r.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg pos
      rw [eq,Rat.cast_def]
    · have zn:p=0:=Int.toNat_of_nonpos (le_of_not_ge pos)
      have neg:(r:ℝ)<0:=by rw [Rat.cast_def];exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge pos) qr
      rw [zn,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg (by linarith only [hx.1,neg] : 0≤x-(r:ℝ))]
      linarith
  have b:=law k t p q tp qp tk
  have s:((C^k*t:ℕ)+1:ℝ)≤(q:ℝ)^ε:=by simpa only [Nat.cast_add,Nat.cast_one] using small
  apply (div_le_iff₀ (Real.rpow_pos_of_pos qr _)).mpr
  rw [Real.rpow_add qr,Real.rpow_two]
  calc
    (1:ℝ) ≤ ((C^k*t:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=b
    _ ≤ (q:ℝ)^ε*q^2*|x-(r:ℝ)|:=by gcongr
    _ = |x-(r:ℝ)| *((r.den:ℝ)^2*(r.den:ℝ)^ε):=by dsimp only [q];ring

theorem fixed_dichotomy {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):
    DyadicLiouville x ∨ ({r:ℚ | |x-(r:ℝ)|<1/(r.den:ℝ)^2}.Infinite ∧ ExponentAtMostTwo x):=by
  by_cases h:DyadicLiouville x
  · exact Or.inl h
  · right
    have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf unit fx n j
    have dom:x∈Icc (0:ℝ) 1:=⟨unit.1.le,by linarith [unit.2]⟩
    exact ⟨Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (Orbit.left_irrational hf unit fx),
      inverse_exponent hf dom (by rw [fx];exact ⟨unit.1.le,by linarith [unit.2]⟩) (by rwa [fx]) (by rwa [fx])⟩

#print axioms inverse_exponent
#print axioms fixed_dichotomy
end MinkowskiSeparation.MixedGrowth

