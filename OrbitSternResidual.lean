import EightDyadicUnits
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

def signedNumerator (n j : ℕ) : ℤ :=
  let v:=Orbit.question j (2^n)
  (v.1:ℤ)-(2:ℤ)^(v.2-n)*j

theorem signed_abs (n j : ℕ) : |signedNumerator n j|=(displacementNumerator n j:ℤ) := by
  let v:=Orbit.question j (2^n)
  let b:=2^(v.2-n)*j
  have eq:signedNumerator n j=(v.1:ℤ)-(b:ℤ):=by dsimp[signedNumerator,v,b]
  rw [eq]
  change |(v.1:ℤ)-(b:ℤ)|=((v.1-b+(b-v.1):ℕ):ℤ)
  rcases le_total b v.1 with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem image_row {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    vertex v.2 v.1=(j,2^n) := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,_,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  have eq:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  apply exact_preimage_vertex hf (Nat.two_pow_pos n) js.le ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left _) sz
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq

theorem image_residual {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    sternResidual v.2 v.1=(2:ℤ)^n*signedNumerator n j := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,_,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more
  change v.1<2^v.2 at sz
  change sternResidual v.2 v.1=_
  rw [←residual_closed_form v.2 v.1 sz.le,image_row hf depth odd js]
  change (v.1:ℤ)*(2^n:ℕ)-(2:ℤ)^v.2*j=(2:ℤ)^n*((v.1:ℤ)-(2:ℤ)^(v.2-n)*j)
  have e : (2:ℤ)^v.2=2^n*2^(v.2-n):=by nth_rw 1 [show v.2=n+(v.2-n) by omega];exact pow_add _ _ _
  rw [e];push_cast;ring

theorem image_abs_residual {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    |sternResidual v.2 v.1|=(2:ℤ)^n*displacementNumerator n j := by
  dsimp only
  rw [image_residual hf depth odd js,abs_mul,signed_abs,abs_of_pos (by positivity)]

theorem image_not_pure {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let y:=(j:ℝ)/2^n
    ∀ t:ℕ,|f (f y)-f y|≠1/(2:ℝ)^t := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more;change v.1%2=1 at po;change v.1<2^v.2 at sz
  have eq:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  change ∀ t:ℕ,|f (f ((j:ℝ)/2^n))-f ((j:ℝ)/2^n)|≠1/(2:ℝ)^t
  intro t pure_
  rw [eq] at pure_
  have one:=(global_unit_iff hf (by omega) po sz).mp ⟨t,pure_⟩
  have abs_:=image_abs_residual hf depth odd js
  change |sternResidual v.2 v.1|=_ at abs_
  rw [one] at abs_
  have od:=all_numerator_parity hf odd depth (by omega) js
  have dp:1≤(displacementNumerator n j:ℤ):=by exact_mod_cast (show 1≤displacementNumerator n j by omega)
  have p:(4:ℤ)≤2^n:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) depth)
  nlinarith only [dp,p,abs_,mul_nonneg (sub_nonneg.mpr dp) (by linarith only [p] : (0:ℤ)≤2^n)]

theorem next_diatomic {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1≤1 →
    diatomic (displacementNumerator v.2 v.1)=2^n*displacementNumerator n j := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more;change v.1%2=1 at po;change v.1<2^v.2 at sz
  change normalizedStep f v.2 v.1≤1 → diatomic (displacementNumerator v.2 v.1)=2^n*displacementNumerator n j
  intro near_
  have eq:=global_diatomic_step hf po (by omega) (by omega) sz near_
  have ab:=image_abs_residual hf depth odd js
  change |sternResidual v.2 v.1|=_ at ab
  exact_mod_cast eq.symm.trans ab

#print axioms image_residual
#print axioms image_not_pure
#print axioms next_diatomic
end MinkowskiSeparation.Stern

