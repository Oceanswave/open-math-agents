import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1
import Mathlib
/-! Reduce uniqueness to two tests of the slopes of chords from lower fixed points. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R3
def H1 : Prop := ∃f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀x∈Set.Ioo (5/12:ℝ) (3/7),f x=x → (∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,(∃q:ℚ,(q:ℝ)=t) ∧ |t-x|<δ ∧ (37/10)*|t-x| < |f t-x|) ∨ (∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,t≠x → |t-x|<δ → 27*|t-x| < 100*|f t-x|)
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → (∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n j).1 < 3*(V n j).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ j*(V n j).2 < 2^n*(V n j).1) → ∃x∈Set.Ioo (5/12:ℝ) (3/7),f x=x ∧ (∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,t≠x ∧ |t-x|<δ ∧ 100*|f t-x|≤27*|t-x|) ∧ (∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤2*|t-x|)
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H1:=by
  rintro ⟨f,hf,rule⟩ witness rev
  obtain ⟨x,s,fx,F,δ,dp,B⟩:=witness f hf rev
  rcases rule x s fx with H|H
  · obtain ⟨t,U,_,d,g⟩:=H δ dp
    linarith only [g,B t U d,abs_nonneg (t-x)]
  · obtain ⟨e,pos,A⟩:=H
    obtain ⟨t,U,ne,d,g⟩:=F e pos
    exact (not_lt_of_ge g) (A t U ne d)
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R3
