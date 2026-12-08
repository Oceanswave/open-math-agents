import TwoSidedFiniteCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalBoundary (U:Set ℝ):Prop:=∀ x:ℝ,Irrational x → x∈closure U → x∈U

theorem rational_open_interval (a b:ℚ):rationalBoundary (Ioo (a:ℝ) (b:ℝ)):=by
  intro x irr near
  have h:=closure_minimal (Ioo_subset_Icc_self (a:=(a:ℝ)) (b:=(b:ℝ))) isClosed_Icc near
  exact ⟨h.1.lt_of_ne (fun eq=>irr ⟨a,eq⟩),h.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)⟩

theorem boundary_union {U V:Set ℝ} (a:rationalBoundary U) (b:rationalBoundary V):rationalBoundary (U∪V):=by
  intro x irr hit;rw [closure_union] at hit
  exact hit.elim (fun h=>Or.inl (a x irr h)) (fun h=>Or.inr (b x irr h))

theorem boundary_empty:rationalBoundary ∅:=by simp [rationalBoundary]

theorem rational_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r:ℚ} (unit:(r:ℝ)∈Icc (0:ℝ) 1):
    ∃ s:ℚ,(s:ℝ)=f (r:ℝ):=by
  let a:=r.num.toNat
  let b:=r.den
  have rat:0≤r:=by exact_mod_cast unit.1
  have num:0≤r.num:=Rat.num_nonneg.mpr rat
  have B:0<(b:ℝ):=by exact_mod_cast r.pos
  have same:(r:ℝ)=(a:ℝ)/b:=by
    have ca:(r.num.toNat:ℝ)=(r.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg num)
    rw [Rat.cast_def];dsimp[a,b];rw [ca]
  have fit:a≤b:=by exact_mod_cast (div_le_one B).mp (same ▸ unit.2)
  rw [same,Orbit.question_eq hf a b r.pos fit]
  exact ⟨((Orbit.question a b).1:ℚ)/2^(Orbit.question a b).2,by push_cast;rfl⟩

theorem sided_rational_boundary {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ)):
    rationalBoundary (sidedArc f Q dir v):=by
  cases v with
  | inl r=>
    change rationalBoundary (driftArc f r)
    unfold driftArc
    split <;> rename_i ok
    · obtain ⟨s,eq⟩:=rational_value hf ok
      rw [←eq];exact boundary_union (rational_open_interval r s) (rational_open_interval s r)
    · exact boundary_empty
  | inr v=>
    obtain ⟨p,q⟩:=v
    change rationalBoundary (signedArc f Q dir (p,q))
    unfold signedArc;dsimp only;split
    · cases dir with
      | false=>
        simp only [Bool.false_eq_true,if_false]
        split
        · have I:=rational_open_interval ((p:ℚ)/q) ((p:ℚ)/q+1/(q:ℚ)^2)
          push_cast at I
          exact I
        · exact boundary_empty
      | true=>
        simp only [if_true]
        split
        · have I:=rational_open_interval ((p:ℚ)/q-1/(q:ℚ)^2) ((p:ℚ)/q)
          push_cast at I
          exact I
        · exact boundary_empty
    · exact boundary_empty

#print axioms rational_open_interval
#print axioms rational_value
#print axioms sided_rational_boundary
end MinkowskiSeparation.MixedGrowth.Chords

