import RightRepellingExponent
import OrbitBracket
open private MinkowskiLocalSlopes.Mesh.Orbit.between MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem extremal_exponents {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      ExponentAtMostTwo l ∧ ExponentAtMostTwo u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  let a:ℝ:=5/12
  let b:ℝ:=3/7
  have a0:0≤a:=by norm_num [a]
  have ab:a≤b:=by norm_num [a,b]
  have b1:b≤1:=by norm_num [b]
  have sl:f a<a:= (MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).1
  have sr:b<f b:= (MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).2
  let K:={x:ℝ | x∈Icc a b ∧ f x=x}
  have dom:Icc a b ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cl:IsClosed K:=(isClosed_Icc : IsClosed (Icc a b)).isClosed_eq (hf.1.mono dom) continuousOn_id
  have co:IsCompact K:=isCompact_Icc.of_isClosed_subset cl (fun _ h=>h.1 : K ⊆ Icc a b)
  obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf a0 b1 ab sl.le sr.le
  have ne:K.Nonempty:=⟨z,hz,fz⟩
  obtain ⟨l,hl,least⟩:=co.exists_isLeast ne
  obtain ⟨u,hu,greatest⟩:=co.exists_isGreatest ne
  have inner (t:ℝ) (h:t∈K):t∈Ioo a b:=by
    obtain ⟨⟨at_,tb⟩,ft⟩:=h
    exact ⟨lt_of_le_of_ne at_ (by rintro rfl;linarith),lt_of_le_of_ne tb (by rintro rfl;linarith)⟩
  have half (t:ℝ) (h:t∈K):t∈Ioo (0:ℝ) (1/2):=by
    have l:=h.1.1
    have r:=h.1.2
    dsimp [a,b] at l r
    constructor <;> linarith
  refine ⟨l,u,inner l hl,inner u hu,hl.2,hu.2,?_,?_,fun x mem eq=>⟨least ⟨mem,eq⟩,greatest ⟨mem,eq⟩⟩⟩
  · apply exponent_left hf (half l hl) hl.2 (inner l hl).1
    intro v av vl
    by_contra! pos
    obtain ⟨w,hw,fw⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf a0 (vl.le.trans (dom hl.1).2) av.le sl.le pos.le
    have before:=least (show w∈K from ⟨⟨hw.1,hw.2.trans (vl.le.trans hl.1.2)⟩,fw⟩)
    exact (not_le.mpr vl) (before.trans hw.2)
  · apply exponent_right hf (half u hu) hu.2 (inner u hu).2
    intro v uv vb
    by_contra! neg
    obtain ⟨w,hw,fw⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf ((dom hu.1).1.trans uv.le) b1 vb.le neg.le sr.le
    have after:=greatest (show w∈K from ⟨⟨hu.1.1.trans (uv.le.trans hw.1),hw.2⟩,fw⟩)
    exact (not_le.mpr uv) (hw.1.trans after)

#print axioms extremal_exponents
end MinkowskiSeparation.MixedGrowth

