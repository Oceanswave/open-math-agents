import ProjectiveSupportLanguage
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem support_from_secant {F : ℝ → ℝ} {s : Box} {u : ℝ} (up : 0 ≤ u) (bp : 0 < s.b)
    (det : s.b*s.c=s.a*s.d+1) (sec : SecantSupport F s u) : Supports F u (slope s u) := by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have cr:=ray_below_tangent det wr wu
  rw [ray_difference det wr.ne' wu.ne'] at cr
  have g:=mul_le_mul_of_nonneg_left cr (Nat.cast_nonneg (α:=ℝ) s.m)
  apply (sec r rp).trans
  unfold slope
  convert g using 1 <;> ring

theorem suffix_shift {y : ℝ} (yp : 0 ≤ y) (m n : ℕ) :
    address (suffixValue y m) n=block (bit y) m n := by
  have s0:0 ≤ suffixValue y m:=sub_nonneg.mpr (cell_address yp m).1
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) s0)).mpr
  obtain ⟨l,r⟩:=cell_address yp (m+n)
  rw [block_address yp,pow_add] at l r
  push_cast at l r
  unfold suffixValue
  constructor <;> linarith only [l,r]

theorem suffix_nondyadic {y : ℝ} (nd : Nondyadic y) (m : ℕ) : Nondyadic (suffixValue y m) := by
  intro n j eq
  apply nd (m+n) (2^n*address y m+j)
  unfold suffixValue at eq
  have h:=(eq_div_iff (by positivity : (2:ℝ)^n≠0)).mp eq
  apply (eq_div_iff (by positivity : (2:ℝ)^(m+n)≠0)).mpr
  rw [pow_add];push_cast
  linarith only [h]

theorem supported_ordinate_bounds {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ} (zp : 0 ≤ z)
    (nd : Nondyadic (ordinate f z)) : ordinate f z ∈ Ico (0:ℝ) 1 := by
  have dom:=rayUnit_mem zp
  let x:=rayUnit z
  have xu:x∈Icc (0:ℝ) 1:=⟨dom.1,dom.2.le⟩
  have l:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by simp) xu dom.1
  have r:=Orbit.increasing hf xu (show (1:ℝ)∈Icc 0 1 by simp) dom.2.le
  rw [hf.2.1] at l
  rw [hf.2.2.1] at r
  refine ⟨l,r.lt_of_ne ?_⟩
  have h:=nd 0 1
  norm_num at h
  exact h

theorem upper_support_suffix_exact {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) (m : ℕ) :
    let cell:=oddsBox (mesh m (address (ordinate f z) m))
    ∃ u : ℝ,0 < u ∧ ray cell u=z ∧ 0 < slope cell u ∧ Supports (ordinate f) u (slope cell u*P) ∧
      ordinate f u=suffixValue (ordinate f z) m := by
  let y:=ordinate f z
  let x:=rayUnit z
  let i:=address y m
  let s:=mesh m i
  let u:=param s x
  have dom:=rayUnit_mem zp.le
  have unit:=supported_ordinate_bounds hf zp.le nd
  obtain ⟨fit,l,r⟩:=graph_interior hf ⟨dom.1,dom.2.le⟩ unit nd m
  have b:0 < s.b:=positive m i
  have d:0 < s.d:=positive m (i+1)
  obtain ⟨up,atX⟩:=param_at_point (s:=s) b d l r
  change 0 < u at up
  have proper:=proper_mesh m i fit
  have det:=oriented m i fit
  have reach:Jump.Reach s:=⟨m,i,fit,rfl⟩
  have root:Supports (ordinate f) (projective x) P:=by
    dsimp only [x];rwa [projective_rayUnit zp.le]
  have sec:=supported_tail_secants hf reach proper det up atX pp root
  have bp:0 < (oddsBox s).b:=Nat.sub_pos_of_lt proper.1
  have tangent:=support_from_secant up.le bp (odds_det proper det) sec
  let p:=slope (oddsBox s) u
  have ppos:0 < p:=by
    have mp:(0:ℝ) < (oddsBox s).m:=by change 0 < ((2^m:ℕ):ℝ);positivity
    dsimp only [p,slope,weight]
    positivity
  have atRoot:ray (oddsBox s) u=z:=((odds_ray proper up.le).2.trans (congrArg projective atX)).trans (projective_rayUnit zp.le)
  refine ⟨u,up,atRoot,ppos,?_,?_⟩
  · intro v vp
    have h:=tangent v vp
    change ordinate f v/P-ordinate f u/P ≤ p*(v-u) at h
    rw [←sub_div] at h
    linarith only [(div_le_iff₀ pp).mp h]
  · have value:(s.m:ℝ)*f (ray s u)=s.j+ordinate f u:=
      Chart.mesh_conjugacy m i fit f hf 1 u (by norm_num) up.le (by linarith only [up])
    rw [atX] at value
    change ((2^m:ℕ):ℝ)*y=(address y m:ℝ)+ordinate f u at value
    push_cast at value
    change ordinate f u=(2:ℝ)^m*y-address y m
    linarith only [value]

theorem upper_support_suffix {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) (m : ℕ) :
    ∃ u L : ℝ,0 < u ∧ 0 < L ∧ Supports (ordinate f) u L ∧ ordinate f u=suffixValue (ordinate f z) m := by
  obtain ⟨u,up,_,lp,line_,eq⟩:=upper_support_suffix_exact hf zp pp line nd m
  exact ⟨u,_,up,mul_pos lp pp,line_,eq⟩

theorem supported_avoids_all {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z))
    (m n l k : ℕ) : ¬above n l (block (bit (ordinate f z)) m n) k := by
  obtain ⟨u,L,up,lp,tan,eq⟩:=upper_support_suffix hf zp pp line nd m
  have nd_:=suffix_nondyadic nd m
  have clear:=clear_at_support hf up lp tan (eq ▸ nd_) n l k
  rw [eq,suffix_shift (supported_ordinate_bounds hf zp.le nd).1] at clear
  exact clear

#print axioms upper_support_suffix
#print axioms supported_avoids_all
end MinkowskiSeparation.MixedGrowth.Chords

