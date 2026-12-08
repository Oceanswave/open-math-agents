import DyadicNumeratorWitness
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set CenterGrowth

theorem numerator_parity {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) : displacementNumerator n j%2=1 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨long,po,_,_⟩:=numerator_code hf odd win
  change n+2*n/5 < v.2 at long
  change v.1%2=1 at po
  let t:=v.2-n-1
  have e:v.2-n=t+1:=by dsimp[t];omega
  change rankDistance v.1 (2^(v.2-n)*j)%2=1
  rw [e,pow_succ,show 2^t*2*j=2*(2^t*j) by ring]
  unfold rankDistance
  omega

theorem exact_displacement_numerator {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    let v:=Orbit.question j (2^n)
    |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨long,_,_,val⟩:=numerator_code hf odd win
  change n+2*n/5 < v.2 at long
  let t:=v.2-n
  have e:v.2=n+t:=by dsimp[t];omega
  change (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^t at val
  change _=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2
  rw [e,pow_add]
  apply (eq_div_iff (by positivity : (2:ℝ)^n*2^t≠0)).mpr
  have v':= (eq_div_iff (by positivity : (2:ℝ)^t≠0)).mp val
  linarith only [v']

theorem pure_step_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    (∃ t:ℕ,|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/(2:ℝ)^t) ↔ displacementNumerator n j=1 := by
  let D:=displacementNumerator n j
  let N:=(Orbit.question j (2^n)).2
  have po:D%2=1:=numerator_parity hf odd win
  have val:=exact_displacement_numerator hf odd win
  change |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(D:ℝ)/(2:ℝ)^N at val
  rw [val]
  constructor
  · rintro ⟨t,eq⟩
    have e:D*2^t=2^N:=by
      have cr:=(div_eq_div_iff (by positivity : (2:ℝ)^N≠0) (by positivity : (2:ℝ)^t≠0)).mp eq
      rw [one_mul] at cr;exact_mod_cast cr
    have cop:D.Coprime (2^N):=(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr po)).pow_right _
    exact Nat.eq_one_of_dvd_coprimes cop (dvd_refl D) (e ▸ dvd_mul_right D (2^t))
  · intro h;exact ⟨N,by change D=1 at h;rw [h,Nat.cast_one]⟩

theorem new_pure_step_forces_nine {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j t : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) (other : (n,j)≠(6,27))
    (pure_ : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/(2:ℝ)^t) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z :=
  small_numerator_forces_nine hf odd win other (by
    rw [(pure_step_iff hf odd win).mp ⟨t,pure_⟩]
    exact Nat.two_pow_pos _)

#print axioms exact_displacement_numerator
#print axioms pure_step_iff
#print axioms new_pure_step_forces_nine
end MinkowskiSeparation.Stern

