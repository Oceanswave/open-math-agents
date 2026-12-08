import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3_H1_R1_H1_R1
/-! Check the five exceptional binary midpoints. Credit: @Oceanswave. -/
namespace MinkowskiSplitArithmetic
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega

private def Law := fun (G:ℕ→ℕ→ℕ×ℕ)=>∀p q:ℕ,G p q=(if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let t:=G p (q-p);(t.1,t.2+1) else let t:=G (2*p-q) p;(2^t.2+t.1,t.2+1))
private theorem unique_question {G:ℕ→ℕ→ℕ×ℕ} (h:Law G):G=question:=by
  funext p q
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [h p q,question]
    by_cases pz:p=0
    · simp [pz]
    · simp only [if_neg pz]
      by_cases ge:q≤p
      · simp [ge]
      · simp only [if_neg ge]
        by_cases low:2*p≤q
        · simp only [if_pos low,ih (q-p) (by omega) p]
        · simp only [if_neg low,ih p (by omega) (2*p-q)]
end MinkowskiSplitArithmetic
open MinkowskiSplitArithmetic
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3_H1_R1_H1_R1.H3:=by
  intro G law n i listed
  have e:G=question:=unique_question law
  subst G
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  rcases listed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
