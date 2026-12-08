import ContactRepeatTest
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh

theorem six_window {s:ℕ→Bool} (spacing:zeroSpacing s 4 6) (rec_:recurrentDigits s):
    ∃ T:ℕ,∀ m≥T,Mixed s m (m+6):=by
  obtain ⟨T,gaps⟩:=spacing
  obtain ⟨Z,zt,first⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z ≤ i ∧ i ≤ j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,first,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  refine ⟨Z,?_⟩
  intro m late v
  cases v
  · obtain ⟨i,_,ia,iz,close⟩:=covered (m+5) (by omega)
    exact ⟨i,by omega,by omega,iz⟩
  · cases eq:s m
    · obtain ⟨d,dl,_,_,ones⟩:=gaps m (by omega) eq
      exact ⟨m+1,by omega,by omega,ones 1 (by decide) (by omega)⟩
    · exact ⟨m,le_rfl,by omega,eq⟩

theorem contact_six_window {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,Mixed (bit x) m (m+6):=by
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have unit:x∈Ico (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have rec_:=nondyadic_recurrent half.1.le nd
  rcases contact with peak|valley
  · exact six_window (oriented_spacing (max_forbidden hf unit fx nd peak) rec_) rec_
  · have rr:=recurrence_flip rec_
    obtain ⟨T,all_⟩:=six_window (oriented_spacing (min_forbidden hf half fx valley) rr) rr
    refine ⟨T,?_⟩
    intro m late v
    obtain ⟨i,im,hi,e⟩:=all_ m late (!v)
    exact ⟨i,im,hi,by simpa using congrArg Bool.not e⟩

#print axioms contact_six_window
end MinkowskiSeparation.MixedGrowth.Chords
