import FiniteSwapDetection
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Set

theorem normalized_form (q:Quadratic) {X Y:ℝ} (pos:0 < X+Y) :
    (X+Y)^2*q.eval (1-Y/(X+Y)) (Y/(X+Y))=q.eval X Y := by
  unfold Quadratic.eval form
  field_simp [pos.ne'];ring

theorem normalize_sign (q:Quadratic) (bits:ℕ→Bool) (n k:ℕ) {u v:ℝ} (up:0 < u) (vp:0 < v) :
    let w:=digitsMatrix bits n k
    0 < q.eval (1-normalized w u v) (normalized w u v) ↔
      0 < (q.restrict w.a w.b w.c w.d).eval u v := by
  let w:=digitsMatrix bits n k
  let X:ℝ:=w.a*u+w.c*v
  let Y:ℝ:=w.b*u+w.d*v
  have a:0 < (w.a:ℝ):=by exact_mod_cast (matrix_scale bits n k).1
  have pos:0 < X+Y:=by dsimp[X,Y];positivity
  change 0 < q.eval (1-Y/(X+Y)) (Y/(X+Y)) ↔ _
  rw [eval_restrict]
  change _ ↔ 0 < q.eval X Y
  rw [←normalized_form q pos,mul_pos_iff_of_pos_left (sq_pos_of_pos pos)]

theorem complete_detection (q:Quadratic) (bits:ℕ→Bool) (n:ℕ) {t:ℝ}
    (member:∀ k:ℕ,∃ u v:ℝ,0 < u ∧ 0 < v ∧ normalized (digitsMatrix bits n k) u v=t) :
    0 < q.eval (1-t) t ↔
      ∃ k:ℕ,let w:=digitsMatrix bits n k;(q.restrict w.a w.b w.c w.d).positive=true := by
  have test (w:Word) :
      (q.restrict w.a w.b w.c w.d).positive=true ↔
      ∀ u v:ℝ,0 < u → 0 < v → 0 < (q.restrict w.a w.b w.c w.d).eval u v:=strictCone_iff ..
  constructor
  · intro pos
    have cont:ContinuousAt (fun t:ℝ=>q.eval (1-t) t) t:=by unfold Quadratic.eval form;fun_prop
    obtain ⟨k,ok⟩:=catches_strict bits n member cont pos
    exact ⟨k,(test _).mpr (fun u v up vp=>(normalize_sign q bits n k up vp).mp (ok u v up vp))⟩
  · rintro ⟨k,hit⟩
    obtain ⟨u,v,up,vp,eq⟩:=member k
    rw [←eq]
    exact (normalize_sign q bits n k up vp).mpr ((test _).mp hit u v up vp)

theorem actual_member {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (fy:f y=y) (nd:Nondyadic y) (n:ℕ) :
    let z:=param (cellAt y n) y
    ∀ k:ℕ,∃ u v:ℝ,0 < u ∧ 0 < v ∧ normalized (digitsMatrix (bit y) n k) u v=z/(1+z) := by
  let z:=param (cellAt y n) y
  dsimp only
  intro k
  let w:=digitsMatrix (bit y) n k
  let v:=param (cellAt y (n+k)) y
  obtain ⟨vp,xp,id⟩:=future_coordinates hf unit fy nd n k
  let X:ℝ:=w.a+w.c*v
  change 0 < X at xp
  change X*z=(w.b:ℝ)+w.d*v at id
  have zp:0 < z:=by
    obtain ⟨_,l,r⟩:=fixed_interior hf unit fy nd n
    exact (param_at_point (s:=cellAt y n) (positive ..) (positive ..) l r).1
  refine ⟨1,v,by norm_num,vp,?_⟩
  dsimp only [normalized];rw [mul_one,mul_one]
  change ((w.b:ℝ)+w.d*v)/(X+((w.b:ℝ)+w.d*v))=z/(1+z)
  rw [←id];field_simp <;> ring

theorem at_fixed_point {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (fy:f y=y) (nd:Nondyadic y) (n:ℕ) :
    let s:=cellAt y n
    let z:=tailAt y n
    (4*s.m*Swaps.energy 1 z < pairMass s z ↔
      ∃ k:ℕ,forbidden01 s (digitsMatrix (bit y) (n+2) k)=true) ∧
    (pairMass s z < 4*s.m*Swaps.energy 1 z ↔
      ∃ k:ℕ,forbidden10 s (digitsMatrix (bit y) (n+2) k)=true) := by
  let s:=cellAt y n
  let z:=tailAt y n
  let q:=baseForm s.b s.d s.m
  let t:=z/(1+z)
  have mem:=actual_member hf unit fy nd (n+2)
  have zp:0 < z:=by
    obtain ⟨_,l,r⟩:=fixed_interior hf unit fy nd (n+2)
    exact (param_at_point (s:=cellAt y (n+2)) (positive ..) (positive ..) l r).1
  have scale:=normalized_form q (X:=1) (Y:=z) (by linarith : 0 < 1+z)
  change (1+z)^2*q.eval (1-t) t=q.eval 1 z at scale
  rw [show q.eval 1 z=pairMass s z-4*s.m*Swaps.energy 1 z from (eval_base s 1 z).trans (value_at_unit s z)] at scale
  have pos:0 < (1+z)^2:=by positivity
  have left:=complete_detection q (bit y) (n+2) mem
  have right:=complete_detection q.neg (bit y) (n+2) mem
  change (4*s.m*Swaps.energy 1 z < pairMass s z ↔ _) ∧ (pairMass s z < 4*s.m*Swaps.energy 1 z ↔ _)
  constructor
  · apply Iff.trans _ left
    rw [←sub_pos,←scale,mul_pos_iff_of_pos_left pos];rfl
  · have neg_eq (k:ℕ) :
        let w:=digitsMatrix (bit y) (n+2) k
        q.neg.restrict w.a w.b w.c w.d=(q.restrict w.a w.b w.c w.d).neg:=by
      dsimp [Quadratic.restrict,Quadratic.neg];congr 1 <;> ring
    have rest:(∃ k:ℕ,let w:=digitsMatrix (bit y) (n+2) k;(q.neg.restrict w.a w.b w.c w.d).positive=true) ↔
        ∃ k:ℕ,forbidden10 s (digitsMatrix (bit y) (n+2) k)=true:=by
      apply exists_congr;intro k;dsimp only;rw [neg_eq];rfl
    apply Iff.trans _ (right.trans rest)
    change _ ↔ 0 < q.neg.eval (1-t) t
    rw [eval_neg,neg_pos]
    rw [←sub_neg,←scale];exact ⟨fun h=>neg_of_mul_neg_right h pos.le,fun h=>mul_neg_of_pos_of_neg pos h⟩

#print axioms complete_detection
#print axioms at_fixed_point
end MinkowskiSeparation.MixedGrowth.Chords.Swap

