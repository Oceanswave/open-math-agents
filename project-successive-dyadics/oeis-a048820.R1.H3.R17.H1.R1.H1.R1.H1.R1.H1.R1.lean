import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! A small residual at a Farey birth gives two consecutive small dyadic displacements. The second return is equivalent to an explicit one-sided integer test. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := ∃ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j<2^m → 5*2^n<12*i → 7*i<3*2^n → let y:=(i:ℝ)/(2:ℝ)^n;|f y-y|<1/(8*((2:ℝ)^n)^3) → ¬(∃ P N:ℕ,P%2=1 ∧ P<2^N ∧ f y=(P:ℝ)/2^N ∧ |f ((P:ℝ)/2^N)-(P:ℝ)/2^N|<1/(2:ℝ)^N)
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j<2^m → 5*2^n<12*i → 7*i<3*2^n → (2*(n:ℤ)+4)*(V n i).2*|(i:ℤ)*(V n i).2-(2:ℤ)^n*(V n i).1|<(2:ℤ)^n → let y:=(i:ℝ)/(2:ℝ)^n;|f y-y|<1/(8*((2:ℝ)^n)^3)
def H3 : Prop := ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ n i:ℕ,2≤n → i%2=1 → i<2^n → let y:=(i:ℝ)/(2:ℝ)^n;|f y-y|≤1/(((2:ℝ)^n)^2) → ∃ P N:ℕ,P%2=1 ∧ P<2^N ∧ f y=(P:ℝ)/2^N ∧ |f ((P:ℝ)/2^N)-(P:ℝ)/2^N|<1/(2:ℝ)^N
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨f,hf,none⟩ first_ second m j
  dsimp only
  intro fit lo hi
  by_contra! small
  have first:=first_ f hf m j fit lo hi small
  let n:=m+1
  let i:=2*j+1
  have sz:i<2^n:=by dsimp[i,n];rw [pow_succ];omega
  have depth:2≤n:=by
    by_contra! low
    have eq:m=0:=by dsimp[n] at low;omega
    subst m;norm_num at fit lo hi;omega
  let M:ℝ:=2^n
  have positive:0<M:=by dsimp[M];positivity
  have one:1≤M:=one_le_pow₀ (by norm_num)
  have cap:1/(8*M^3)≤1/M^2:=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left one (sq_nonneg M),pow_pos positive 3]
  exact none m j fit lo hi first (second f hf n i depth (by dsimp[i];omega) sz (first.le.trans cap))
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1
