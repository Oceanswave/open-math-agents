import SternRankNumerators
import PurePowerDisplacement
import EuclideanBirthStep
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

def sternResidual (n j : ℕ) : ℤ :=
  (j:ℤ)*diatomic (2^n-j)-((2^n-j:ℕ):ℤ)*diatomic j

theorem residual_closed_form (n j : ℕ) (fit : j≤2^n) :
    (j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1=sternResidual n j := by
  obtain ⟨a,b⟩:=coeff_root n j fit
  rw [coefficients_diatomic n j fit] at a b
  rw [a,b]
  dsimp only [sternResidual,Prod.fst,Prod.snd]
  rw [Nat.cast_sub fit]
  push_cast;ring

theorem exact_diatomic_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) (near_ : normalizedStep f n j≤1) :
    |sternResidual n j|=(diatomic (displacementNumerator n j):ℤ) := by
  obtain ⟨jp,js,_,_,_⟩:=seed_data win
  let v:=Orbit.question j (2^n)
  let t:=v.2-n
  obtain ⟨big,_,sz,val⟩:=numerator_code hf odd win
  change n+2*n/5<v.2 at big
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

theorem unit_residual_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) (one : |sternResidual n j|=1) :
    normalizedStep f n j<1 := by
  obtain ⟨jp,js,_,_,late⟩:=seed_data win
  let i:=j-1
  have idx:i+1=j:=by dsimp[i];omega
  have res:fanResidual n i=sternResidual n j:=by
    unfold fanResidual den
    rw [idx];exact residual_closed_form n j js.le
  have bound:(Nat.fib (n+2):ℤ)<(2:ℤ)^n:=by
    exact_mod_cast (Nat.fib_mono (show n+2≤n+2*n/5+2 by omega)).trans_lt (two_fifths_grid n late)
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

theorem pure_iff_unit_residual {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    (∃ t:ℕ,|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/(2:ℝ)^t) ↔ |sternResidual n j|=1 := by
  rw [pure_step_iff hf odd win]
  constructor
  · intro eq
    have small:displacementNumerator n j≤2^(2*n/5):=eq ▸ Nat.two_pow_pos _
    have id:=exact_diatomic_step hf odd win (small_numerator_near hf odd win small).le
    rw [eq] at id
    exact id.trans (by decide +kernel)
  · intro one
    have id:=exact_diatomic_step hf odd win (unit_residual_near hf odd win one).le
    rw [one] at id
    exact (unit_odd _ (numerator_parity hf odd win)).mp (by exact_mod_cast id.symm)

#print axioms exact_diatomic_step
#print axioms pure_iff_unit_residual
end MinkowskiSeparation.Stern

