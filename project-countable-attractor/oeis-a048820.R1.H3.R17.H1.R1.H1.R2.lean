import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1
import Mathlib
/-! Reduce the absence of reversed crossings to the cardinality and local expansion of the lower fixed set. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R2
def H1 : Prop := ∃f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ({x∈Set.Ioo (5/12:ℝ) (3/7) | f x=x}).Countable ∧ ∀x∈Set.Ioo (5/12:ℝ) (3/7),f x=x → ∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,|t-x|<δ ∧ |t-x| < |f t-x|
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ({x∈Set.Ioo (5/12:ℝ) (3/7) | f x=x}).Countable → (∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n j).1 < 3*(V n j).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ j*(V n j).2 < 2^n*(V n j).1) → ∃x∈Set.Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤|t-x|)
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H1:=by
  rintro ⟨f,hf,count,expands⟩ witness rev
  obtain ⟨x,win,fx,δ,pos,all_⟩:=witness f hf count rev
  obtain ⟨t,u,close,steep⟩:=expands x win fx δ pos
  exact (not_lt_of_ge (all_ t u close)) steep
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R2
