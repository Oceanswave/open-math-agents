import RationalAffineCrossing
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem irrational_extremal_height {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (test : finiteRepeatTest) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (extremum : IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) : Irrational (f x-x) := by
  rintro ⟨r,eq⟩
  have dp : 0 < (r.den:ℝ):=by exact_mod_cast r.pos
  rw [Rat.cast_def] at eq
  have h : (r.den:ℝ)*f x=r.den*x+r.num:=by
    have e:=(div_eq_iff dp.ne').mp eq
    linarith only [e]
  apply rational_affine_crossing hf test hx r.den r.den r.num r.pos r.pos h
  simpa only [div_self dp.ne',one_mul] using extremum

theorem seed_extremal_heights {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (test : finiteRepeatTest) :
    ∃ a b : ℝ,a∈Ioo (5/12:ℝ) (3/7) ∧ b∈Ioo (5/12:ℝ) (3/7) ∧
      IsMinOn (fun t=>f t-t) (Icc (5/12:ℝ) (3/7)) a ∧ IsMaxOn (fun t=>f t-t) (Icc (5/12:ℝ) (3/7)) b ∧
      Irrational (f a-a) ∧ Irrational (f b-b) := by
  let I:=Icc (5/12:ℝ) (3/7)
  have sub:I⊆Icc (0:ℝ) 1:=fun t h=>⟨by linarith [h.1],by linarith [h.2]⟩
  have cont : ContinuousOn (fun t=>f t-t) I:=(hf.1.mono sub).sub continuousOn_id
  have non : I.Nonempty:=nonempty_Icc.mpr (by norm_num)
  obtain ⟨a,wa,lo⟩:=isCompact_Icc.exists_isMinOn non cont
  obtain ⟨b,wb,hi⟩:=isCompact_Icc.exists_isMaxOn non cont
  have left:= (mesh_value hf (by decide : 13 ≤ 2^5)).2
  have right:= (mesh_value hf (by decide : 14 ≤ 2^5)).2
  have bot:= (mesh_value hf (by decide : 417 ≤ 2^10)).2
  have top:= (mesh_value hf (by decide : 111 ≤ 2^8)).2
  rw [show point 5 13=(5/12:ℝ) by norm_num [point,vertex,add]] at left
  rw [show point 5 14=(3/7:ℝ) by norm_num [point,vertex,add]] at right
  rw [show point 10 417=(28/67:ℝ) by norm_num [point,vertex,add]] at bot
  rw [show point 8 111=(14/33:ℝ) by norm_num [point,vertex,add]] at top
  have down : f a-a ≤ f (28/67)-28/67:=lo (show (28/67:ℝ)∈I by dsimp[I];constructor <;> norm_num)
  have up : f (14/33)-14/33 ≤ f b-b:=hi (show (14/33:ℝ)∈I by dsimp[I];constructor <;> norm_num)
  have innerA:a∈Ioo (5/12:ℝ) (3/7):=by
    refine ⟨wa.1.lt_of_ne ?_,wa.2.lt_of_ne ?_⟩
    · intro eq;rw [←eq,left,bot] at down;norm_num at down
    · intro eq;rw [eq,right,bot] at down;norm_num at down
  have innerB:b∈Ioo (5/12:ℝ) (3/7):=by
    refine ⟨wb.1.lt_of_ne ?_,wb.2.lt_of_ne ?_⟩
    · intro eq;rw [←eq,left,top] at up;norm_num at up
    · intro eq;rw [eq,right,top] at up;norm_num at up
  have extremeA : IsLocalMin (fun t=>f t-t) a:=by
    filter_upwards [Icc_mem_nhds innerA.1 innerA.2] with y hy using lo hy
  have extremeB : IsLocalMax (fun t=>f t-t) b:=by
    filter_upwards [Icc_mem_nhds innerB.1 innerB.2] with y hy using hi hy
  exact ⟨a,b,innerA,innerB,lo,hi,
    irrational_extremal_height hf test ⟨by linarith [innerA.1],by linarith [innerA.2]⟩ (Or.inr extremeA),
    irrational_extremal_height hf test ⟨by linarith [innerB.1],by linarith [innerB.2]⟩ (Or.inl extremeB)⟩

#print axioms irrational_extremal_height
#print axioms seed_extremal_heights
end MinkowskiSeparation.MixedGrowth.Chords

