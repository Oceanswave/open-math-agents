import GlobalNumeratorCriterion
import SternDisplacement
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem global_diatomic_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (depth : 2≤n) (jp : 0<j) (js : j<2^n) (near_ : normalizedStep f n j≤1) :
    |sternResidual n j|=(diatomic (displacementNumerator n j):ℤ) := by
  let v:=Orbit.question j (2^n)
  let t:=v.2-n
  obtain ⟨big,_,sz,val⟩:=all_numerator_code hf odd depth jp js
  change n<v.2 at big
  change v.1<2^v.2 at sz
  change normalizedStep f n j=(displacementNumerator n j:ℝ)/2^t at val
  have sum:n+t=v.2:=by dsimp [t];omega
  rw [val] at near_
  have cap:displacementNumerator n j≤2^t:=by exact_mod_cast (div_le_one (by positivity)).mp near_
  change (v.1-2^t*j)+(2^t*j-v.1)≤2^t at cap
  have d:=nearby_rank_diatomic n j t v.1 jp js (by omega) (by omega)
  rw [sum] at d
  have hyp:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have yval : f ((j:ℝ)/(2^n:ℕ))=(v.1:ℝ)/2^v.2:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hyp
  have vert:=exact_preimage_vertex hf (Nat.two_pow_pos n) js.le
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left n) sz yval
  rw [vert] at d
  unfold det at d
  rw [←residual_closed_form n j js.le]
  have dist:displacementNumerator n j=(v.1-2^t*j)+(2^t*j-v.1):=rfl
  rw [dist]
  push_cast at d
  simpa only [mul_comm (j:ℤ),mul_comm ((2:ℤ)^n)] using d

theorem global_unit_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (depth : 2≤n) (jp : 0<j) (js : j<2^n) (one : |sternResidual n j|=1) :
    normalizedStep f n j<1 := by
  let i:=j-1
  have idx:i+1=j:=by dsimp[i];omega
  have res:fanResidual n i=sternResidual n j:=by
    unfold fanResidual den
    rw [idx];exact residual_closed_form n j js.le
  have bound:(Nat.fib (n+2):ℤ)<(2:ℤ)^n:=by
    have h:Nat.fib (n+2)<2^n:=by
      by_cases late:6≤n
      · exact (Nat.fib_mono (show n+2≤n+2*n/5+2 by omega)).trans_lt (two_fifths_grid n late)
      · interval_cases n <;> decide
    exact_mod_cast h
  have cap (k:ℕ) : (den n k:ℤ)<(2:ℤ)^n :=
    lt_of_le_of_lt (by exact_mod_cast (Orbit.fib_mesh n k).1) bound
  have lcap:=cap i
  have rcap:=cap (i+2)
  have sign:fanResidual n i=1 ∨ fanResidual n i= -1:=by
    rw [←res] at one;rcases le_total 0 (fanResidual n i) with h|h
    · rw [abs_of_nonneg h] at one;omega
    · rw [abs_of_nonpos h] at one;omega
  have gap:=signed_dyadic_gap_at hf (n:=n) (i:=i) (idx ▸ js) 0
  have step:|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|<1/(2:ℝ)^n:=by
    dsimp only at gap
    simp only [idx,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] at gap
    apply gap.mpr
    have lp:0≤(den n i:ℤ):=by positivity
    have rp:0≤(den n (i+2):ℤ):=by positivity
    rcases sign with h|h <;> rw [h] <;> constructor <;> nlinarith
  unfold normalizedStep
  linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp step]


theorem global_unit_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    (∃ t:ℕ,|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/(2:ℝ)^t) ↔ |sternResidual n j|=1 := by
  have jp:0<j:=by omega
  have od:=all_numerator_parity hf odd depth jp js
  have val:=all_exact_displacement hf odd depth jp js
  constructor
  · rintro ⟨t,w⟩
    have w': |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=((1:ℕ):ℝ)/2^t:=by simpa using w
    have d:=equal_odd_significands od (show 1%2=1 by decide) (val.symm.trans w')
    obtain ⟨lt,_,_,eq⟩:=all_numerator_code hf odd depth jp js
    have near_:normalizedStep f n j≤1:=by
      rw [eq,d,Nat.cast_one]
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    rw [global_diatomic_step hf odd depth jp js near_,d];decide +kernel
  · intro one
    have eq:=global_diatomic_step hf odd depth jp js (global_unit_near hf odd depth jp js one).le
    rw [one] at eq
    have d:displacementNumerator n j=1:=(unit_odd _ od).mp (by exact_mod_cast eq.symm)
    refine ⟨(Orbit.question j (2^n)).2,?_⟩
    change _=(displacementNumerator n j:ℝ)/(2:ℝ)^_ at val
    simpa only [d,Nat.cast_one] using val

theorem ninth_unit_determinant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (other : foldedRank n j∉basicRanks)
    (unit : |sternResidual n j|=1) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z := by
  obtain ⟨t,h⟩:=(global_unit_iff hf depth odd js).mpr unit
  exact ninth_pure_step hf depth odd js other h

#print axioms global_unit_iff
#print axioms ninth_unit_determinant
end MinkowskiSeparation.Stern

