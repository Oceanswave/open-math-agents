import FixedAndRational3000000
import HalfLocal
import LocalRationalEvidence
import CanonicalIrrationality
import SiblingExtinction
open private OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
open private MinkowskiSeparation.Witnesses.pre MinkowskiSeparation.Witnesses.precell from LocalRationalEvidence
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

theorem lower_seed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fixed:f x=x):x∈cell 16 27549:=by
  obtain ⟨s,hs,hx,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x half fixed) fixed
  obtain ⟨_,_,l,r⟩:=MinkowskiSeparation.Witnesses.precell hf hs hit
  change x=MinkowskiSeparation.Witnesses.pre s at hx
  rw [←hx] at l r
  apply mem_cell.mpr;norm_num [Located];exact ⟨l,r⟩

theorem lower_digits {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x): ⌊(2:ℝ)^3000000*x⌋₊=Jump.cell3000000.j :=
  fixed_digits_3000000 hf (lower_seed hf half fx) fx

theorem lower_uniqueness_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    (∀ x∈Ioo (0:ℝ) (1/2),∀ y∈Ioo (0:ℝ) (1/2),f x=x → f y=y → x=y) ↔
    ∀ n:ℕ,∃ t:ℕ,extinct t (other (registers n))=true:=by
  rw [←exact_register_criterion hf]
  exact ⟨fun h x hx y hy=>h x (unit hx) y (unit hy),
    fun h x hx y hy fx fy=>h x (lower_seed hf hx fx) y (lower_seed hf hy fy) fx fy⟩
#print axioms lower_digits
#print axioms lower_uniqueness_iff
end MinkowskiSeparation.Bisection

