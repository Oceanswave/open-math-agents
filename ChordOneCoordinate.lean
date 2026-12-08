import FareySupportingChord
import Mathlib.Order.ConditionallyCompleteLattice.Basic
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Set

theorem other_coordinate {A B : ℤ} (J R : Frac) (bp : 0 < B)
    (order : 0 < det J R) (left_ : A*J.1 < B*R.1) : A*J.2 < B*R.2 := by
  change 0 < (J.1:ℤ)*R.2-(J.2:ℤ)*R.1 at order
  have jp:0 < (J.1:ℤ):=by
    by_contra! le
    have z:(J.1:ℤ)=0:=by omega
    rw [z,zero_mul] at order
    have a:0 ≤ (J.2:ℤ)*R.1:=by positivity
    omega
  have a:=mul_le_mul_of_nonneg_right left_.le (show 0 ≤ (J.2:ℤ) by positivity)
  have b:=mul_pos bp order
  apply (mul_lt_mul_iff_left₀ jp).mp
  linarith only [a,b]

def oneCoordinate (N l j k : ℕ) : Prop :=
  let L:=weights N l;let J:=weights N j;let R:=weights N k
  l < j ∧ j < k ∧ k ≤ 2^N ∧ 0 < det L J ∧ 0 < det J R ∧
    (((j:ℤ)+1-l)*det L R)*J.1 < (((k:ℤ)-l)*det L J)*R.1

theorem above_iff_one (N l j k : ℕ) : above N l j k ↔ oneCoordinate N l j k := by
  constructor
  · rintro ⟨a,b,c,d,e,g,_⟩
    exact ⟨a,b,c,d,e,g⟩
  · rintro ⟨a,b,c,d,e,g⟩
    have pos:0 < (k:ℤ)-l:=by omega
    exact ⟨a,b,c,d,e,g,(other_coordinate _ _ (mul_pos pos d) e g).le⟩

theorem supporting_line_of_chords {F : ℝ → ℝ} {z : ℝ} (zp : 0 < z)
    (chords : ∀ u v : ℝ, 0 ≤ u → u < z → z < v →
      (F v-F z)/(v-z) ≤ (F z-F u)/(z-u)) :
    ∃ slope : ℝ, ∀ v : ℝ, 0 ≤ v → F v-F z ≤ slope*(v-z) := by
  let S:Set ℝ:={p | ∃ v : ℝ,z < v ∧ p=(F v-F z)/(v-z)}
  have occupied:S.Nonempty:=⟨_,z+1,by linarith,rfl⟩
  have bounded:BddAbove S:=⟨_,fun p ⟨v,h,eq⟩=>eq ▸ chords 0 v le_rfl zp h⟩
  refine ⟨sSup S,?_⟩
  intro v nonneg
  rcases lt_trichotomy v z with l|eq|r
  · have le:sSup S ≤ (F z-F v)/(z-v):=csSup_le occupied (fun p ⟨u,h,e⟩=>e ▸ chords v u nonneg l h)
    have bound:=(le_div_iff₀ (sub_pos.mpr l)).mp le
    linarith only [bound]
  · simp [eq]
  · have le:(F v-F z)/(v-z) ≤ sSup S:=le_csSup bounded ⟨v,r,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr r)).mp le

#print axioms above_iff_one
#print axioms supporting_line_of_chords
end MinkowskiSeparation.MixedGrowth.Chords

