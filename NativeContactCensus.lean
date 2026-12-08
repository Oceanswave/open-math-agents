import NativeTangentContact
/-! Three lower fixed points force either two distinct fixed contacts or a finite pair of Farey vertices with reversed displacement signs. The integer row has no dependence on the function. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1
open Set OMA.S_oeis_a048820
open scoped Topology
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ¬∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n j).1 < 3*(V n j).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ j*(V n j).2 < 2^n*(V n j).1
def H2 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → let contact:ℝ→Prop:=fun x:ℝ=>IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x
  ∀ a∈Ioo (5/12:ℝ) (3/7),∀ b∈Ioo (5/12:ℝ) (3/7),f a=a → f b=b → contact a → contact b → a=b
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ p q:ℝ,5/12 < p → p < q → q < 3/7 → p < f p → f q < q → ∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n j).1 < 3*(V n j).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ j*(V n j).2 < 2^n*(V n j).1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17.H1:=by
  intro none only detect f hf a wa b wb fa fb ab z wz fz
  let C:ℝ→Prop:=fun x:ℝ=>IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x
  have pair (u v:ℝ) (wu:u∈Ioo (5/12:ℝ) (3/7)) (wv:v∈Ioo (5/12:ℝ) (3/7)) (fu:f u=u) (fv:f v=v) (uv:u < v):C u ∨ C v:=by
    let c:=(u+v)/2
    have uc:u < c:=by dsimp [c];linarith
    have cv:c < v:=by dsimp [c];linarith
    by_cases pos:∃ p∈Ioo (5/12:ℝ) c,p < f p
    · obtain ⟨p,wp,fp⟩:=pos
      apply Or.inr;apply Or.inr
      have near:Ioo c (3/7:ℝ)∈𝓝 v:=Ioo_mem_nhds cv wv.2
      filter_upwards [near] with t wt
      change f v-v ≤ f t-t
      rw [fv,sub_self];apply sub_nonneg.mpr
      exact le_of_not_gt (fun h=>none (detect f hf p t wp.1 (wp.2.trans wt.1) wt.2 fp h))
    · apply Or.inl;apply Or.inl
      have near:Ioo (5/12:ℝ) c∈𝓝 u:=Ioo_mem_nhds wu.1 uc
      filter_upwards [near] with t wt
      change f t-t ≤ f u-u
      rw [fu,sub_self];exact sub_nonpos.mpr (le_of_not_gt (fun h=>pos ⟨t,wt,h⟩))
  have any (u v:ℝ) (wu:u∈Ioo (5/12:ℝ) (3/7)) (wv:v∈Ioo (5/12:ℝ) (3/7)) (fu:f u=u) (fv:f v=v) (ne:u≠v):C u ∨ C v:=by
    rcases lt_or_gt_of_ne ne with l|g
    · exact pair u v wu wv fu fv l
    · exact (pair v u wv wu fv fu g).symm
  by_contra! distinct
  have unique:=only f hf
  rcases pair a b wa wb fa fb ab with ca|cb
  · rcases any b z wb wz fb fz distinct.2.symm with cb|cz
    · exact ab.ne (unique a wa b wb fa fb ca cb)
    · exact distinct.1 (unique z wz a wa fz fa cz ca)
  · rcases any a z wa wz fa fz distinct.1.symm with ca|cz
    · exact ab.ne (unique a wa b wb fa fb ca cb)
    · exact distinct.2 (unique z wz b wb fz fb cz cb)
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1

#print axioms OMA.R_oeis_a048820_R1_H3_R17_H1_R1.main
