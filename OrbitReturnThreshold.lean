import OrbitSternResidual
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

def forwardDen (n j : ℕ) : ℕ :=
  let v:=Orbit.question j (2^n)
  if 0≤ signedNumerator n j then den v.2 (v.1+1) else den v.2 (v.1-1)

theorem forwardDen_pos (n j : ℕ) : 0<forwardDen n j := by
  unfold forwardDen;dsimp only
  split <;> exact positive _ _

theorem one_sided_strip {A L R Z : ℤ} (ap : 0<A) (lp : 0≤L) (rp : 0≤R) :
    (-A<L*Z ∧ R*Z<A) ↔ (if 0≤Z then R else L)*|Z|<A := by
  by_cases s:0≤Z
  · rw [if_pos s,abs_of_nonneg s]
    exact and_iff_right ((neg_lt_zero.mpr ap).trans_le (mul_nonneg lp s))
  · have z:Z≤0:=by omega
    rw [if_neg s,abs_of_nonpos z,mul_neg]
    have bound:R*Z<A:=(mul_nonpos_of_nonneg_of_nonpos rp z).trans_lt ap
    omega

theorem next_level_bound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (k : ℕ) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔
      (forwardDen n j+k*2^n)*2^n*displacementNumerator n j<2^v.2 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change v.1%2=1 at po;change v.1<2^v.2 at sz
  have p:v.1-1+1=v.1:=by omega
  have p':v.1-1+2=v.1+1:=by omega
  have thresh:=signed_dyadic_gap_at hf (n:=v.2) (i:=v.1-1) (p ▸ sz) k
  dsimp only at thresh
  rw [p,p'] at thresh
  simp only [Nat.cast_pow,Nat.cast_ofNat] at thresh
  have q:den v.2 v.1=2^n:=congrArg Prod.snd (image_row hf depth odd js)
  have E:fanResidual v.2 (v.1-1)=sternResidual v.2 v.1:=by
    unfold fanResidual den;rw [p];exact residual_closed_form _ _ sz.le
  rw [q,E,image_residual hf depth odd js] at thresh
  let T:ℤ:=(2:ℤ)^n*signedNumerator n j
  have A:0<(2:ℤ)^v.2:=by positivity
  have Mpos:0<(2:ℤ)^n:=by positivity
  have L:0≤(den v.2 (v.1-1):ℤ)+k*(2^n:ℕ):=by positivity
  have R:0≤(den v.2 (v.1+1):ℤ)+k*(2^n:ℕ):=by positivity
  have ar:=one_sided_strip (Z:=T) A L R
  have side:0≤T ↔ 0≤ signedNumerator n j:=mul_nonneg_iff_of_pos_left Mpos
  simp only [side] at ar
  have ah:|T|=(2:ℤ)^n*displacementNumerator n j:=by dsimp[T];rw [abs_mul,abs_of_pos Mpos,signed_abs]
  rw [ah] at ar
  have sideeq:(if 0≤ signedNumerator n j then (den v.2 (v.1+1):ℤ)+k*(2^n:ℕ) else (den v.2 (v.1-1):ℤ)+k*(2^n:ℕ)) =
      (forwardDen n j:ℤ)+k*(2^n:ℕ):=by dsimp only [forwardDen];split <;> rfl
  rw [sideeq] at ar
  have g:=thresh.trans ar
  change normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔ _
  rw [normalizedStep,lt_div_iff₀ (by positivity)]
  rw [pow_add,lt_div_iff₀ (by positivity)] at g
  have rearr:(2:ℝ)^v.2*|f ((v.1:ℝ)/2^v.2)-(v.1:ℝ)/2^v.2| *2^k=
       |f ((v.1:ℝ)/2^v.2)-(v.1:ℝ)/2^v.2| *(2^v.2*2^k):=by ring
  rw [rearr,g,←mul_assoc]
  norm_cast

theorem scaled_return_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (k : ℕ) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔
      ((forwardDen n j:ℝ)+k*2^n)*normalizedStep f n j<1 := by
  let v:=Orbit.question j (2^n)
  have first:=all_exact_displacement hf odd depth (by omega) js
  change |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/2^v.2 at first
  have crit:=next_level_bound hf depth odd js k
  change normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔ _ at crit ⊢
  rw [crit,normalizedStep,first]
  rw [←mul_assoc,mul_div_assoc',div_lt_one (by positivity)]
  norm_cast

theorem predecessor_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1 → normalizedStep f n j<1 := by
  have eq:=scaled_return_iff hf depth odd js 0
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero] at eq
  change normalizedStep f _ _<1 → normalizedStep f n j<1
  intro near_
  have small:=eq.mp near_
  have dp:1≤(forwardDen n j:ℝ):=by exact_mod_cast forwardDen_pos n j
  have sp:0≤normalizedStep f n j:=by unfold normalizedStep;positivity
  nlinarith only [small,mul_nonneg (sub_nonneg.mpr dp) sp]

#print axioms next_level_bound
#print axioms scaled_return_iff
#print axioms predecessor_near
end MinkowskiSeparation.Stern

