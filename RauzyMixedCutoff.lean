import RauzyScheduledReturns
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open OMA.S_oeis_a048820 Set

theorem mixed_schedule_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃C:ℕ,∀(T D:ℕ) (α:ℝ) (v:FareyBracket α),Irrational α →
      shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
      let L:=v.m+v.n;let k:=v.a+v.b
      0<k → k<(L:ℤ) →
      ∃(H:ℕ→ℤ) (b:ℕ),D≤b ∧ b<D+L ∧
        let A:=visits H k v.m v.n b
        (∀i,central k (H (A i))) ∧ StrictMono A ∧
        (∀i j,A i<j → j<A (i+1) → ¬central k (H j)) ∧
        ∀expand:Bool,let u:=if expand then k else k-1
          (∀i,H (A i)≠u → H (A (i+1))=u →
            if expand then suffixValue x (T+A i)≤ suffixValue x (T+A (i+2))
            else suffixValue x (T+A (i+2))≤ suffixValue x (T+A i)) →
          ∃s:ℕ,T+A s<2*(T+D)+4*L+C ∧ H (A s)≠u ∧
            ∀i≥s,¬(H (A i)=u ∧ H (A (i+1))=u):=by
  obtain ⟨C,all_⟩:=contact_return_cutoff hf half fx contact
  refine ⟨C,fun T D α v irr legal=>?_⟩
  intro L k kp kl
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  obtain ⟨H,walk,read_,budget⟩:=all_ T α v irr legal
  obtain ⟨j,jl,entry⟩:=first_visit kp kl det walk D
  have fit:j<L:=by exact_mod_cast jl
  let b:=D+j
  let A:=visits H k v.m v.n b
  obtain ⟨hits,strict,inter⟩:=visit_schedule kp kl v.mp v.np len det walk b entry
  refine ⟨H,b,by dsimp[b];omega,by dsimp[b];omega,hits,strict,inter,?_⟩
  intro expand u order
  let q:=if expand then v.m else v.n
  have qp : 0 < q := by
    cases expand
    · exact v.np
    · exact v.mp
  have ql : q < L := by
    have := v.mp
    have := v.np
    cases expand <;> dsimp [q,L] <;> omega
  have step (i:ℕ) (tag:H (A i)=u):A (i+1)=A i+q:=by
    change A i+(if H (A i)=k then v.m else v.n)=A i+q
    cases expand <;> simp [u,q] at tag ⊢ <;> omega
  have forbid (i:ℕ) (before:H (A i)≠u) (middle:H (A (i+1))=u):H (A (i+2))≠u:=by
    intro after_
    have dir:=order i before middle
    have choices:=hits i
    change H (A i)=k-1 ∨ H (A i)=k at choices
    cases expand
    · change H (A i)≠k-1 at before
      change H (A (i+2))=k-1 at after_
      exact (not_lt_of_ge dir) (shifted_label_order half.1.le T kp kl det read_ (choices.resolve_left before) after_)
    · change H (A i)≠k at before
      change H (A (i+2))=k at after_
      exact (not_lt_of_ge dir) (shifted_label_order half.1.le T kp kl det read_ after_ (choices.resolve_right before))
  obtain ⟨s,cut,alt,isolated⟩:=label_cutoff qp (fun r N h=>budget r q N qp ql h) step forbid
  refine ⟨s,?_,alt,isolated⟩
  change T+A s<2*(T+b)+2*q+C at cut
  change T+A s<2*(T+D)+4*L+C
  dsimp [b] at cut
  omega

#print axioms repeated_return_blocks
#print axioms suffix_label_order
#print axioms secant_excludes_labels
#print axioms contact_return_cutoff
#print axioms label_cutoff
#print axioms visit_schedule
#print axioms shifted_label_order
#print axioms mixed_schedule_cutoff
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

