import SiblingReduction
/-! Fixed contact exclusion makes each individual sibling occupancy query decidable. Global uniqueness asks whether every discarded sibling answers empty. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R13_H1_R2
def H1 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  let hit:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=>ok v && decide (0≤v.2.2.1*v.2.2.2)) (fun _ prev v=>ok v && (decide (0≤v.2.2.1*v.2.2.2) || prev (L v) || prev (R v)))
  ∀ n:ℕ,4096≤n → ∀ t:ℕ,hit t (off (state n))=false
def H2 : Prop := (∃ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀ x∈Set.Ioo (0:ℝ) (1/2),f x=x → ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)) → (let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  let hit:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=>ok v && decide (0≤v.2.2.1*v.2.2.2)) (fun _ prev v=>ok v && (decide (0≤v.2.2.1*v.2.2.2) || prev (L v) || prev (R v)))
  ∀ n:ℕ,∃ t:ℕ,(hit t (off (state n)) || dead t (off (state n)))=true)
def H3 : Prop := (∃ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀ x∈Set.Ioo (0:ℝ) (1/2),f x=x → ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x))
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R13.H1 := by
  intro none decide_ geom n h
  obtain ⟨t,yes⟩:=(decide_ geom n)
  have no:=none n h t
  rw [no,Bool.false_or] at yes
  exact ⟨t,yes⟩
end OMA.R_oeis_a048820_R1_H3_R13_H1_R2
#print axioms OMA.R_oeis_a048820_R1_H3_R13_H1_R2.main
