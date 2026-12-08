import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

-- RationalForbiddenIntervals
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
noncomputable def forbiddenInterval (f:ℝ→ℝ) (p q:ℕ) : Set ℝ :=
  let r:=(p:ℝ)/q
  Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩
    (if r<f r then Iio (f r) else if f r<r then Ioi (f r) else univ)
theorem open_forbidden (f:ℝ→ℝ) (p q:ℕ):IsOpen (forbiddenInterval f p q):=by
  unfold forbiddenInterval
  apply isOpen_Ioo.inter
  split
  · exact isOpen_Iio
  · split
    · exact isOpen_Ioi
    · exact isOpen_univ
end MinkowskiSeparation.MixedGrowth.Chords

-- FiniteCoverReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalCoverAt (f:ℝ→ℝ) (Q:ℕ):Prop:=
  ∀ x∈Icc (5/12:ℝ) (3/7),∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈forbiddenInterval f p q
noncomputable def effectiveInterval (f:ℝ→ℝ) (Q:ℕ) (v:ℕ×ℕ):Set ℝ:=
  if Q < v.2 ∧ v.1≤v.2 then forbiddenInterval f v.1 v.2 else ∅
theorem finite_cover_iff (f:ℝ→ℝ) (Q:ℕ):
    rationalCoverAt f Q ↔ ∃ S:Finset (ℕ×ℕ),Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,effectiveInterval f Q v := by
  constructor
  · intro cover_
    apply isCompact_Icc.elim_finite_subcover
    · intro v;unfold effectiveInterval;split
      · exact open_forbidden f _ _
      · exact isOpen_empty
    · intro x seed
      obtain ⟨p,q,big,fit,near⟩:=cover_ x seed
      apply mem_iUnion.mpr
      exact ⟨(p,q),by simpa only [effectiveInterval,if_pos (And.intro big fit)] using near⟩
  · rintro ⟨S,all_⟩ x seed
    obtain ⟨v,h⟩:=mem_iUnion.mp (all_ seed)
    obtain ⟨_,hit⟩:=mem_iUnion.mp h
    unfold effectiveInterval at hit
    split at hit <;> rename_i g
    · exact ⟨v.1,v.2,g.1,g.2,hit⟩
    · exact False.elim hit
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4.H2 := by
  exact finite_cover_iff
