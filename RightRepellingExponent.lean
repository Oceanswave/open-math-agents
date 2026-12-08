import OneSidedExponents
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

private theorem reflected_liouville {x:ℝ} (h:Liouville x):Liouville (1-x):=by
  apply forall_liouvilleWith_iff.mp
  intro p
  simpa using (h.liouvilleWith p).nat_sub 1

theorem exponent_right {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x b:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (xb:x<b) (repl:∀ v:ℝ,x<v → v<b → v≤f v):ExponentAtMostTwo x:=by
  rcases fixed_dichotomy hf half fx with bad|⟨_,good⟩
  · let y:=1-x
    let a:=max (1-b) (1/2:ℝ)
    have hy:y∈Ioo (1/2:ℝ) 1:=⟨by dsimp [y];linarith [half.2],by dsimp [y];linarith [half.1]⟩
    have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
    have fy:f y=y:=by dsimp [y];rw [hf.2.2.2.1 x xdom,fx]
    have ay:a<y:=max_lt (by dsimp only [y];linarith) hy.1
    have mirror:∀ v:ℝ,a<v → v<y → f v≤v:=by
      intro v av vy
      have lo:1-b<v:=(le_max_left ..).trans_lt av
      have high:v<1:=vy.trans hy.2
      have mid:(1/2:ℝ)<v:=(le_max_right ..).trans_lt av
      have uv:1-v∈Icc (0:ℝ) 1:=⟨by linarith,by linarith⟩
      have sv:=hf.2.2.2.1 (1-v) uv
      rw [show 1-(1-v)=v by ring] at sv
      have cf:=repl (1-v) (by dsimp only [y] at vy;linarith) (by linarith)
      linarith
    have no:∀ z:ℚ,(1/2:ℝ)<z → (z:ℝ)<1 → f z≠z:=by
      intro z above below h
      have dom:(z:ℝ)∈Icc (0:ℝ) 1:=⟨by linarith,below.le⟩
      have ff:f (1-(z:ℝ))=1-z:=by rw [hf.2.2.2.1 z dom,h]
      have hd:1-(z:ℝ)∈Ioo (0:ℝ) (1/2):=⟨by linarith,by linarith⟩
      have irr:=Orbit.left_irrational hf hd ff
      exact irr ⟨1-z,by push_cast <;> rfl⟩
    have bounds:=repelling_cubic_interval hf (by norm_num : (0:ℝ)≤1/2) le_rfl hy no fy ay mirror
    exact (nonliouville_of_cubic (by dsimp only [y];linarith [half.2] : 0<y) bounds
      (reflected_liouville (dyadic_liouville bad))).elim
  · exact good

theorem liouville_forces_inward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (no:¬ExponentAtMostTwo x):
    (∀ a<x,∃ v:ℝ,a<v ∧ v<x ∧ v<f v) ∧ (∀ b>x,∃ v:ℝ,x<v ∧ v<b ∧ f v<v):=by
  constructor
  · intro a ax;by_contra! h
    exact no (exponent_left hf half fx ax h)
  · intro b xb;by_contra! h
    exact no (exponent_right hf half fx xb h)

#print axioms exponent_right
#print axioms liouville_forces_inward
end MinkowskiSeparation.MixedGrowth

