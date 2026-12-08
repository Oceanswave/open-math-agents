import ReturnLabelSecants
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

private theorem constant_times {H:ℕ→ℤ} {A:ℕ→ℕ} {u:ℤ} {q j:ℕ}
    (step:∀i,H (A i)=u → A (i+1)=A i+q) (same:∀i<j,H (A i)=u):
    A j=A 0+j*q:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [step j (same j (by omega)),ih (fun i less=>same i (by omega)),Nat.add_mul,Nat.one_mul];omega

theorem label_cutoff {T C:ℕ} {H:ℕ→ℤ} {A:ℕ→ℕ} {u:ℤ} {q:ℕ} (qp:0<q)
    (budget:∀b N:ℕ,(∀i≤N,H (b+i*q)=H b) → (N+1)*q<T+b+2*q+C)
    (step:∀i,H (A i)=u → A (i+1)=A i+q)
    (forbid:∀i,H (A i)≠u → H (A (i+1))=u → H (A (i+2))≠u):
    ∃s:ℕ,T+A s<2*(T+A 0)+2*q+C ∧ H (A s)≠u ∧
      ∀i≥s,¬(H (A i)=u ∧ H (A (i+1))=u):=by
  classical
  have escape:∃i,H (A i)≠u:=by
    by_contra! all_
    let N:=T+A 0+2*q+C
    have hits:∀i≤N,H (A 0+i*q)=H (A 0):=by
      intro i _
      rw [←constant_times (j:=i) step (fun k _=>all_ k),all_,all_]
    have high:=budget (A 0) N hits
    have low:N+1≤(N+1)*q:=by simpa using Nat.mul_le_mul_left (N+1) (show 1≤q by omega)
    omega
  let s:=Nat.find escape
  have changed:H (A s)≠u:=Nat.find_spec escape
  have first:∀i<s,H (A i)=u:=fun i hi=>Classical.not_not.mp (Nat.find_min escape hi)
  have distance:=constant_times step first
  have bounded:T+A s<2*(T+A 0)+2*q+C:=by
    by_cases sz:s=0
    · rw [sz];omega
    · have init:=first 0 (by omega)
      have hits:∀i ≤ s-1,H (A 0+i*q)=H (A 0):=by
        intro i hi
        rw [←constant_times (j:=i) step (fun j hj=>first j (by omega)),first i (by omega),init]
      have high:=budget (A 0) (s-1) hits
      rw [show s-1+1=s by omega] at high
      omega
  refine ⟨s,bounded,changed,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base=>exact fun h=>changed h.1
  | succ i hi ih=>
    rintro ⟨x,y⟩
    by_cases p:H (A i)=u
    · exact ih ⟨p,x⟩
    · exact forbid i p x y

theorem contact_label_cutoff {f:ℝ→ℝ} (hf:OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Set.Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃C:ℕ,∀(T:ℕ) (α:ℝ) (v:FareyBracket α),Irrational α →
      shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
      ∃H:ℕ→ℤ,Walk (v.a+v.b) (v.m+v.n:ℕ) H ∧
      ∀(A:ℕ→ℕ) (u:ℤ) (q:ℕ),0<q → q<v.m+v.n →
      (∀i,H (A i)=u → A (i+1)=A i+q) →
      (∀i,H (A i)≠u → H (A (i+1))=u → H (A (i+2))≠u) →
      ∃s:ℕ,T+A s<2*(T+A 0)+2*q+C ∧ H (A s)≠u ∧ ∀i≥s,¬(H (A i)=u ∧ H (A (i+1))=u):=by
  obtain ⟨C,all_⟩:=contact_return_cutoff hf half fx contact
  refine ⟨C,fun T α v irr legal=>?_⟩
  obtain ⟨H,walk,_,budget⟩:=all_ T α v irr legal
  exact ⟨H,walk,fun A u q qp ql step forbid=>label_cutoff qp (fun b N h=>budget b q N qp ql h) step forbid⟩

#print axioms repeated_return_blocks
#print axioms suffix_label_order
#print axioms secant_excludes_labels
#print axioms contact_return_cutoff
#print axioms label_cutoff
#print axioms contact_label_cutoff
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

