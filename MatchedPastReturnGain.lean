import MixedTraceBuffer
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

def returnGain (l u:V) (M:Word):ℝ≥0:=pair l (applyWord M u)/pair l u

theorem cone_return_gain {h:ℝ≥0} {l e u:V} (co:cone h e l) (M:Word) (ep:0<pair e u) (lp:0<pair l u):
    returnGain l u M≤h*returnGain e u M ∧ returnGain e u M≤h*returnGain l u M:=by
  obtain ⟨s,sp,low,high⟩:=co
  have bounds (v:V):s*pair e v≤pair l v ∧ pair l v≤(h*s)*pair e v:=by
    obtain ⟨ll,lr⟩:=low
    obtain ⟨hl,hr⟩:=high
    change s*e.1≤l.1 at ll
    change s*e.2≤l.2 at lr
    change l.1≤h*s*e.1 at hl
    change l.2≤h*s*e.2 at hr
    simp only [pair,mul_add,←mul_assoc]
    constructor <;> gcongr
  let v:=applyWord M u
  unfold returnGain
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ lp ep,div_le_div_iff₀ ep lp]
  constructor
  · apply (mul_le_mul_iff_right₀ sp).mp
    calc s*(pair l v*pair e u)=pair l v*(s*pair e u):=by ring
         _ ≤ ((h*s)*pair e v)*pair l u:=mul_le_mul' (bounds v).2 (bounds u).1
         _ = s*(h*pair e v*pair l u):=by ring
  · apply (mul_le_mul_iff_right₀ sp).mp
    calc s*(pair e v*pair l u)=(s*pair e v)*pair l u:=by ring
         _ ≤ pair l v*((h*s)*pair e u):=mul_le_mul' (bounds v).1 (bounds u).2
         _ = s*(h*pair l v*pair e u):=by ring

theorem finite_past_gain {w:List Bool} {ws:List (List Bool)} (first:Floor 1 (matrixWord w))
    (blocks:∀ v∈ws,Floor 1 (matrixWord v)) (z v:ℝ≥0) (M:Word) (u:V) (L:ℕ) (size:L+2≤ws.length):
    let ctx:=matrixWord (w++ws.flatten)
    let l:V:=(1,wordRay ctx z)
    let e:V:=(1,wordRay ctx v)
    0<pair e u → 0<pair l u →
    let g:ℝ:=returnGain e u M
    let a:ℝ:=returnGain l u M
    (g^2+1<(2:ℝ)^L → a^2<(2:ℝ)^L) ∧ ((2:ℝ)^L+1<g^2 → (2:ℝ)^L<a^2):=by
  intro ctx l e ep lp
  obtain ⟨up,down⟩:=cone_return_gain (block_cone first blocks z v) M ep lp
  apply MinkowskiSeparation.ReturnGap.distorted_gain_sign (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) L ws.length size
  · have eq:((distortion ws.length:ℝ≥0):ℝ)=1+1/(4:ℝ)^ws.length:=by simp [distortion]
    rw [←eq]
    exact (NNReal.coe_le_coe.mpr up)
  · have eq:((distortion ws.length:ℝ≥0):ℝ)=1+1/(4:ℝ)^ws.length:=by simp [distortion]
    rw [←eq]
    exact (NNReal.coe_le_coe.mpr down)

#print axioms cone_return_gain
#print axioms finite_past_gain
end
end MinkowskiSeparation.Swaps.Distortion

