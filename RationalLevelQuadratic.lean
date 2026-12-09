import PeriodicLevelTest
import RationalLevelWords
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

noncomputable def homogeneous (s:Box) (u v:ℝ):ℝ:=
  ((s.a:ℝ)*u+s.c*v)*(u+v)-v*((s.b:ℝ)*u+s.d*v)

theorem clear_residual (s:Box) {u v:ℝ} (pos:0<u+v):
    residual s (v/(u+v))*(u+v)^2=homogeneous s u v:=by
  unfold residual homogeneous
  field_simp [pos.ne']
  ring

theorem rational_level_in_chart {e j d i:ℕ} (idx:j<2^e) (period:i<2^d) (dp:0<d)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (U:0≤u) (V:0≤v) (S:0<u+v):
    let x:=Chart.frac (mesh e j) u v
    let y:=((j:ℝ)+(i:ℝ)/((2:ℝ)^d-1))/(2:ℝ)^e
    (f x≤y ↔ 0≤homogeneous (mesh d i) u v) ∧ (y≤f x ↔ homogeneous (mesh d i) u v≤0):=by
  dsimp only
  let t:=v/(u+v)
  have T:t∈Icc (0:ℝ) 1:=⟨div_nonneg V S.le,(div_le_one S).mpr (by linarith only [U])⟩
  have h:=Chart.mesh_conjugacy e j idx f hf u v U V S
  change ((2^e:ℕ):ℝ)*f (Chart.frac (mesh e j) u v)=(j:ℝ)+f t at h
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  have Q:=periodic_level period dp hf T
  have eq:=clear_residual (mesh d i) S
  change residual (mesh d i) t*(u+v)^2=_ at eq
  have sqp:0<(u+v)^2:=sq_pos_of_pos S
  have powp:0<(2:ℝ)^e:=by positivity
  rw [le_div_iff₀ powp,div_le_iff₀ powp,mul_comm _ ((2:ℝ)^e),h]
  simp only [add_le_add_iff_left]
  rw [Q.1,Q.2,←eq]
  exact ⟨(mul_nonneg_iff_of_pos_right sqp).symm,⟨fun l=>mul_nonpos_of_nonpos_of_nonneg l sqp.le,fun l=>le_of_not_gt (fun k=>l.not_gt (mul_pos k sqp))⟩⟩

theorem rational_level_certificate {p q:ℕ} (fit:p<q):
    ∃ e j d i:ℕ,j<2^e ∧ 0<d ∧ i<2^d ∧ ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀u v:ℝ,0≤u → 0≤v → 0<u+v →
    (f (Chart.frac (mesh e j) u v)≤(p:ℝ)/q ↔ 0≤homogeneous (mesh d i) u v) ∧
    ((p:ℝ)/q≤f (Chart.frac (mesh e j) u v) ↔ homogeneous (mesh d i) u v≤0):=by
  obtain ⟨e,j,d,i,hj,hd,hi,eq⟩:=rational_word fit
  refine ⟨e,j,d,i,hj,hd,hi,?_⟩
  intro f hf u v U V S
  rw [eq]
  exact rational_level_in_chart hj hi hd hf U V S
#print axioms rational_level_in_chart
#print axioms rational_level_certificate
end MinkowskiSeparation.LevelTest
