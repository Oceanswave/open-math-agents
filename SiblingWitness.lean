import SiblingExtinction
import SiblingReduction
import LocalRationalEvidence
open private MinkowskiSeparation.Witnesses.precell MinkowskiSeparation.Witnesses.pre from LocalRationalEvidence
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

private theorem lost_root {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (hx:x∈cell 16 27549) (hy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y) (diff:x≠y):
    ∃ n:ℕ,∀ d:ℕ,extinct d (other (registers n))=false:=by
  by_contra! clears
  have follow {z:ℝ} (hz:z∈cell 16 27549) (fz:f z=z) (n:ℕ):z∈bracket n:=by
    induction n with
    | zero=>exact hz
    | succ n ih=>
      rw [←split_union n] at ih
      rcases ih with keep|off
      · exact keep
      · obtain ⟨d,dead⟩:=clears n
        have h:=survives_fixed hf hz fz (16+n+1) (sibling n) d off
        rw [←(sibling_shape n).1,encode_sibling] at h
        exact (dead h).elim
  exact diff (path_unique (follow hx fx) (follow hy fy))

theorem competing_sibling : OMA.R_oeis_a048820_R1_H3_R13.H3:=by
  change ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
    ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∃ n:ℕ,∀ d:ℕ,extinct d (other (registers n))=false
  intro f hf s hs fs t ht ft st
  obtain ⟨_,as_,sl,sr⟩:=MinkowskiSeparation.Witnesses.precell hf hs fs
  obtain ⟨_,at_,tl,tr⟩:=MinkowskiSeparation.Witnesses.precell hf ht ft
  have law (v:ℝ) (l:27549 ≤ 65536*v) (r:65536*v ≤ 27550):v∈cell 16 27549:=by
    apply mem_cell.mpr
    norm_num [Located]
    exact ⟨l,r⟩
  apply lost_root hf (law _ sl sr) (law _ tl tr) as_ at_
  apply ne_of_lt
  apply (div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [ht.2])).mpr
  nlinarith only [st]
end MinkowskiSeparation.Bisection
#print axioms MinkowskiSeparation.Bisection.competing_sibling
