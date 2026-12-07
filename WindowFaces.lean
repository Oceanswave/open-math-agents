import UniformDyadicDimension
import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
open Set Finset OMA.S_oeis_a048820

theorem from_faces
    (face0 : Cert ws 64 (⟨⟨-268435456,-268435456,0,0⟩,⟨-268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    (face1 : Cert ws 64 (⟨⟨268435456,-268435456,0,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    (face2 : Cert ws 64 (⟨⟨-268435456,-268435456,0,0⟩,⟨268435456,-268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    (face3 : Cert ws 64 (⟨⟨-268435456,268435456,0,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    (face4 : Cert ws 64 (⟨⟨-268435456,-268435456,268435456,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    (face5 : Cert ws 64 (⟨⟨-268435456,-268435456,0,268435456⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256))
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) : (Scale.cells f 8 n j).card≤64 := by
  classical
  let Q:=Scale.cells f 8 n j
  obtain ⟨v,base,faces,all⟩:=normalized hf n j 8 268435456 (by norm_num)
  have data_ (i : ℕ) (mem : i∈Q) : i<256 ∧ Occupied f n j 8 i:=by
    obtain ⟨lim,occupied⟩:=Finset.mem_filter.mp mem
    exact ⟨Finset.mem_range.mp lim,occupied⟩
  have full : ∀ i∈Q,i∈List.range 256:=fun i mem=>List.mem_range.mpr (data_ i mem).1
  have valid : SoundFor ws Q v:=by
    intro r hr i mem
    obtain ⟨cap,occ⟩:=data_ i mem
    obtain ⟨x,y,unit_,l,h,a,b,xy⟩:=all i cap occ
    have e : ws[i]! =window 8 i:=exact_table ⟨i,cap⟩
    rw [e]
    exact integer_corners hr base.1.2.2.1 base.1.2.2.2 unit_ xy l h a b
  rcases faces with e|e|e|e|e|e
  · apply face0 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply face1 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply face2 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply face3 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply face4 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply face5 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
theorem dim_three_quarters {f : ℝ→ℝ} (cap : ∀ n j,(Scale.cells f 8 n j).card≤64) :
    dimH {x∈Icc (0:ℝ) 1 | f x=x} ≤ ENNReal.ofReal (3/4:ℝ) := by
  have h:=Scale.dimension_from_capacity (h:=8) (K:=64) (by decide) (by decide) cap
  have exponent : Scale.scaleExponent 8 64=3/4:=by
    change Real.log 64 / Real.log ((2:ℝ)^8)=3/4
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow,Real.log_pow]
    have p : 0<Real.log 2:=Real.log_pos (by norm_num)
    norm_num
    field_simp
    ring
  rwa [exponent] at h
#print axioms from_faces
#print axioms dim_three_quarters
end MinkowskiProjective.Bounds.Eight
