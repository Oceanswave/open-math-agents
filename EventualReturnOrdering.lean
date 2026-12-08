import RauzyMixedCutoff
import MatchedPastReturnGain
import MatchedExteriorDirections
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Swap Set

private theorem chart_image_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    ordinate f (param (cellAt x n) x)=suffixValue x n:=by
  have I:=fixed_interior hf unit fx nd n
  obtain ⟨zp,back⟩:=param_at_point (s:=cellAt x n) (positive n _) (positive n (address x n+1)) I.2.1 I.2.2
  have eq:(cellAt x n).m*f (ray (cellAt x n) (param (cellAt x n) x))=(cellAt x n).j+ordinate f (param (cellAt x n) x):=
    Chart.reach_conjugacy ⟨n,_,I.1,rfl⟩ f hf 1 _ (by norm_num) zp.le (by linarith only [zp])
  rw [back,fx] at eq
  change ((2^n:ℕ):ℝ)*x=(((address x n):ℕ):ℝ)+_ at eq
  push_cast at eq
  unfold suffixValue
  linarith only [eq]

theorem eventual_return_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃T:ℕ,∀n≥T,∀d:ℕ,let s:=cellAt x n;let t:=cellAt x (n+d);let z:=param s x;let u:=param t x
      let G:=fun r=> (weight t r/weight s r)^2
      (((2:ℝ)^d < G z) → ((2:ℝ)^d < G u) → suffixValue x n ≤ suffixValue x (n+d)) ∧
      ((G z < (2:ℝ)^d) → (G u < (2:ℝ)^d) → suffixValue x (n+d) ≤ suffixValue x n):=by
  obtain ⟨T,all_⟩:=eventual_secants hf unit fx nd peak
  refine ⟨T,fun n late d=>?_⟩
  let s:=cellAt x n
  let t:=cellAt x (n+d)
  let w:=digitsMatrix (bit x) n d
  let z:=param s x
  let u:=param t x
  have hit:w.act s=t:=matrix_fits unit.1 n d
  have scale:w.m=2^d:=(matrix_scale (bit x) n d).2
  have mpos:0<w.m:=scale ▸ Nat.two_pow_pos d
  have sp:0<s.b:=positive n _
  have tp:0<(w.act s).b:=hit ▸ positive (n+d) _
  have sm:0<s.m:=Nat.two_pow_pos n
  obtain ⟨zp,_,first⟩:=all_ n late
  obtain ⟨up,_,last⟩:=all_ (n+d) (by omega)
  change SecantSupport (ordinate f) t u at last
  rw [←hit] at last
  have ex:=order_of_expansion (w:=w) (z:=z) (u:=u) zp.le up.le sp sm tp mpos first last
  have co:=order_of_contraction (w:=w) (z:=z) (u:=u) zp.le up.le sp sm tp mpos first last
  rw [hit,scale,Nat.cast_pow,Nat.cast_ofNat] at ex co
  rw [←chart_image_at hf unit fx nd n,←chart_image_at hf unit fx nd (n+d)]
  exact ⟨fun Z U=>ordinate_increasing hf zp.le up.le (ex Z U),fun Z U=>ordinate_increasing hf up.le zp.le (co Z U)⟩

#print axioms Rotation.Rauzy.repeated_return_blocks
#print axioms Rotation.Rauzy.shifted_label_order
#print axioms Rotation.Rauzy.visit_schedule
#print axioms Rotation.Rauzy.contact_return_cutoff
#print axioms Rotation.Rauzy.label_cutoff
#print axioms Rotation.Rauzy.mixed_schedule_cutoff
#print axioms MinkowskiSeparation.ReturnGap.buffered_direction
#print axioms MinkowskiSeparation.ReturnGap.distortion_allowance
#print axioms MinkowskiSeparation.ReturnGap.distorted_gain_sign
#print axioms MinkowskiSeparation.Swaps.Distortion.cone_return_gain
#print axioms MinkowskiSeparation.Swaps.Distortion.finite_past_gain
#print axioms eventual_return_order
end MinkowskiSeparation.MixedGrowth.Chords

