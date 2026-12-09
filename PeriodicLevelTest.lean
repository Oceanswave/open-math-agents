import RealFareyConjugacy
import NontrivialFixedIrrational
import SeparationMesh
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem mono_strict {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):StrictMonoOn f (Icc (0:ℝ) 1):=by
  intro x hx y hy xy
  have weak:=Orbit.increasing hf hx hy xy.le
  apply lt_of_le_of_ne weak
  intro eq
  obtain ⟨q,xq,qy⟩:=exists_rat_btwn xy
  have hq:(q:ℝ)∈Icc (0:ℝ) 1:=⟨hx.1.trans xq.le,qy.le.trans hy.2⟩
  have sign:0≤q.num:=Rat.num_nonneg.mpr (by exact_mod_cast hq.1)
  have rep:(q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    rw [show (q.num.toNat:ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg sign,Rat.cast_def]
  have D:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
  have fits:q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (div_le_one D).mp (rep ▸ hq.2)
  have img:=Orbit.question_eq hf q.num.toNat q.den q.den_pos fits
  rw [←rep] at img
  have left:=Orbit.increasing hf hx hq xq.le
  have right:=Orbit.increasing hf hq hy qy.le
  have same:f x=f q:=le_antisymm left (right.trans_eq eq.symm)
  have p:=Orbit.dyadic_fiber hf hq _ _ img
  have w:=Orbit.dyadic_fiber hf hx _ _ (same.trans img)
  exact xq.ne (w.trans p.symm)

noncomputable def residual (s:Box) (x:ℝ):ℝ:=
  (s.a:ℝ)*(1-x)+s.c*x-x*((s.b:ℝ)*(1-x)+s.d*x)

theorem periodic_level {n i:ℕ} (fit:i<2^n) (hp:0<n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
    (f x≤(i:ℝ)/((2:ℝ)^n-1) ↔ 0≤residual (mesh n i) x) ∧
    ((i:ℝ)/((2:ℝ)^n-1)≤f x ↔ residual (mesh n i) x≤0):=by
  let s:=mesh n i
  let w:=Chart.frac s (1-x) x
  let den:ℝ:=(s.b:ℝ)*(1-x)+s.d*x
  have S:0<1-x+x:=by linarith
  have h:=Chart.mesh_conjugacy n i fit f hf (1-x) x (sub_nonneg.mpr hx.2) hx.1 S
  have M:0<(2:ℝ)^n-1:=sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  change ((2^n:ℕ):ℝ)*f w=(i:ℝ)+f (x/(1-x+x)) at h
  rw [Nat.cast_pow,Nat.cast_ofNat,show 1-x+x=1 by ring,div_one] at h
  have B:0<(s.b:ℝ):=by exact_mod_cast positive n i
  have D:0<(s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have l0:(s.a:ℝ) ≤ (s.b:ℝ):=by exact (div_le_one B).mp (mesh_value hf fit.le).1.2
  have l1:(s.c:ℝ) ≤ (s.d:ℝ):=by exact (div_le_one D).mp (mesh_value hf (Nat.succ_le_of_lt fit)).1.2
  have denp:0<den:=by
    dsimp [den]
    rcases lt_or_eq_of_le hx.2 with lt|eq
    · exact add_pos_of_pos_of_nonneg (mul_pos B (sub_pos.mpr lt)) (mul_nonneg D.le hx.1)
    · rw [eq];simpa using D
  have W:w∈Icc (0:ℝ) 1:=by
    change 0≤((s.a:ℝ)*(1-x)+s.c*x)/den ∧ ((s.a:ℝ)*(1-x)+s.c*x)/den≤1
    exact ⟨div_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)) (mul_nonneg (by positivity) hx.1)) denp.le,
      (div_le_one denp).mpr (add_le_add (mul_le_mul_of_nonneg_right l0 (sub_nonneg.mpr hx.2)) (mul_le_mul_of_nonneg_right l1 hx.1))⟩
  have ord:=mono_strict hf
  change (_ ↔ 0≤residual s x) ∧ (_ ↔ residual s x≤0)
  constructor
  · rw [le_div_iff₀ M,show 0≤residual s x ↔ x≤w from sub_nonneg.trans (le_div_iff₀ denp).symm,←ord.le_iff_le hx W]
    have e:(f x≤f w) ↔ (2:ℝ)^n*f x≤2^n*f w:=(mul_le_mul_iff_right₀ (by positivity : 0<(2:ℝ)^n)).symm
    rw [e,h]
    constructor <;> intro b <;> linarith only [b]
  · rw [div_le_iff₀ M,show residual s x≤0 ↔ w≤x from sub_nonpos.trans (div_le_iff₀ denp).symm,←ord.le_iff_le W hx]
    have e:(f w≤f x) ↔ (2:ℝ)^n*f w≤2^n*f x:=(mul_le_mul_iff_right₀ (by positivity : 0<(2:ℝ)^n)).symm
    rw [e,h]
    constructor <;> intro b <;> linarith only [b]
#print axioms mono_strict
#print axioms periodic_level
end MinkowskiSeparation.LevelTest
