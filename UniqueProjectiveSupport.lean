import AffineExtremalCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem projective_support_unique {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z A B : ℝ}
    (zp : 0 < z) (ap : 0 < A) (bp : 0 < B) (one : Supports (ordinate f) z A)
    (two : Supports (ordinate f) z B) : A=B := by
  let y:=ordinate f z
  have nd:=nondyadic_at_support hf zp ap one
  have irr:=irrational_at_support hf zp ap one
  have unit:=supported_ordinate_bounds hf zp.le nd
  have rec_:=nondyadic_recurrent unit.1 nd
  obtain ⟨v,mono,visit⟩:=Nat.exists_strictMono_subsequence (P:=fun m=>bit y m=false ∧ bit y (m+1)=true)
    (fun n=>by
      obtain ⟨j,late,zero,one_⟩:=recurring_zero_one rec_ (n+1)
      exact ⟨j,by omega,zero,one_⟩)
  let cell (i : ℕ):=oddsBox (mesh (v i) (address y (v i)))
  have seq (i : ℕ):=upper_support_suffix_exact hf zp ap one nd (v i)
  choose u pos back gain left val using seq
  let g (i : ℕ):=slope (cell i) (u i)
  have first (i : ℕ) : Supports (ordinate f) (u i) (A*g i):=by rw [mul_comm];exact left i
  have second (i : ℕ) : Supports (ordinate f) (u i) (B*g i):=by
    obtain ⟨w,wp,_,_,next_,eq⟩:=upper_support_suffix_exact hf zp bp two nd (v i)
    have same:=same_ordinate_param hf wp.le (pos i).le (eq.trans (val i).symm)
      ((val i) ▸ suffix_nondyadic nd (v i))
    rw [same] at next_
    rw [mul_comm];exact next_
  have inject : Function.Injective u:=by
    intro i j eq
    exact mono.injective (suffix_injective irr ((val i).symm.trans ((congrArg (ordinate f) eq).trans (val j))))
  have range_ (i : ℕ):1/4 ≤ ordinate f (u i) ∧ ordinate f (u i) ≤ 1/2:=by
    rw [val]
    have h:=suffix_chart_bounds unit.1 (visit i).1 (visit i).2
    exact ⟨h.1,h.2.le⟩
  have cA (i : ℕ):1/8 ≤ A*g i ∧ A*g i ≤ 2:=compact_support_scale hf (pos i).le (range_ i) (first i)
  have cB (i : ℕ):1/8 ≤ B*g i ∧ B*g i ≤ 2:=compact_support_scale hf (pos i).le (range_ i) (second i)
  exact le_antisymm
    (SupportingSlope.unique_supported_scale inject (fun i=>(pos i).le) (by norm_num) bp
      (fun i=>(cB i).1) (fun i=>(cB i).2) second first)
    (SupportingSlope.unique_supported_scale inject (fun i=>(pos i).le) (by norm_num) ap
      (fun i=>(cA i).1) (fun i=>(cA i).2) first second)

theorem interior_affine_slope_unique {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A B : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A) (bp : 0 < B)
    (one : IsLocalMax (fun t=>f t-A*t) x) (two : IsLocalMax (fun t=>f t-B*t) x) : A=B :=
  graph_support_unique hf ⟨hx.1.le,hx.2.le⟩ ⟨(interior_ordinate hf hx).1.le,(interior_ordinate hf hx).2⟩
    (affine_max_irrational_ordinate hf hx ap one) (affine_max_nondyadic hf hx ap one) ap bp one two

#print axioms projective_support_unique
#print axioms interior_affine_slope_unique
end MinkowskiSeparation.MixedGrowth.Chords

