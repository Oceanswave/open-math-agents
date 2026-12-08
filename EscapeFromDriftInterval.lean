import ExtremalOuterSigns
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem finite_escape_right {f:ℝ→ℝ} {a b:ℝ} (ab:a≤b) (cont:ContinuousOn f (Icc a b))
    (drift:∀ t∈Icc a b,t<f t):∃ n:ℕ,b < (f^[n]) a:=by
  obtain ⟨z,hz,minz⟩:=isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ab) (cont.sub continuousOn_id)
  let δ:=f z-z
  have dp:0<δ:=sub_pos.mpr (drift z hz)
  by_contra! stay
  have moves (n:ℕ):a+(n:ℝ)*δ≤(f^[n]) a:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have step:=minz (show (f^[n]) a∈Icc a b from ⟨by nlinarith only [ih,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) dp.le],stay n⟩)
      change δ≤f ((f^[n]) a)-(f^[n]) a at step
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      linarith only [step,ih]
  obtain ⟨n,large⟩:=exists_nat_gt ((b-a)/δ)
  have exceed:=(div_lt_iff₀ dp).mp large
  linarith only [exceed,moves n,stay n]

theorem finite_escape_left {f:ℝ→ℝ} {a b:ℝ} (ab:a≤b) (cont:ContinuousOn f (Icc a b))
    (drift:∀ t∈Icc a b,f t<t):∃ n:ℕ,(f^[n]) b<a:=by
  let g:=fun x:ℝ=> -f (-x)
  have map_:MapsTo (fun t:ℝ=> -t) (Icc (-b) (-a)) (Icc a b):=by
    intro t h;exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have con:ContinuousOn g (Icc (-b) (-a)):=(cont.comp continuous_neg.continuousOn map_).neg
  obtain ⟨n,h⟩:=finite_escape_right (neg_le_neg ab) con (fun t ht=>by have v:=drift _ (map_ ht);dsimp [g];linarith only [v])
  have eq (k:ℕ):(g^[k]) (-b)= -(f^[k]) b:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];simp [g]
  rw [eq] at h
  exact ⟨n,neg_lt_neg_iff.mp h⟩

#print axioms finite_escape_right
#print axioms finite_escape_left
end MinkowskiSeparation.MixedGrowth.Chords

