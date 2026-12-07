import SiblingChartRange
namespace MinkowskiSeparation.Bisection.Excursion
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
open MinkowskiSeparation.Bisection.FanDecision

private theorem mix_difference {p q a e k t:ℝ} (qp:0 < q) (ep:0 < e) (ht:t∈Icc (0:ℝ) 1)
    (det:p*e-q*a=k):
    p/q-(p*(1-t)+a*t)/blend q e t=k*span q e t:=by
  have nz:blend q e t≠0:=(blend_pos qp ep ht).ne'
  unfold span
  field_simp [nz,qp.ne']
  unfold blend
  linear_combination t*det

private theorem orient_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    takeLeft (path n) ↔ medPoint n ≤ f (medPoint n):=by
  let s:=path n
  have pp:0 < ((s.b:ℝ)+s.d):=by exact_mod_cast (midpoint_height n).1
  have scale:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have S:(2:ℝ)^(17+n)=2*(s.m:ℝ):=by rw [scale,show 17+n=(16+n)+1 by omega,pow_succ];push_cast;ring
  rw [med_value hf]
  change 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d) ↔
    ((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d) ≤ (2*(s.j:ℝ)+1)/(2:ℝ)^(17+n)
  rw [div_le_div_iff₀ pp (by positivity),S,mul_comm ((s.a:ℝ)+s.c)]
  exact_mod_cast Iff.rfl

private theorem pos_data (n:ℕ):0 < (path n).b ∧ 0 < (path n).d ∧
    (path n).b*(path n).c=(path n).a*(path n).d+1:=by
  obtain ⟨eq,sz⟩:=shape n
  let j:=(path n).j
  change path n=mesh (16+n) j at eq
  rw [eq];exact ⟨positive _ _,positive _ _,oriented _ _ sz⟩

private theorem physical (n:ℕ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    (if takeLeft (path n) then outMap n t-medPoint n else medPoint n-outMap n t)=
      span (medDen n) (outerDen (registers n)) t:=by
  let s:=path n
  obtain ⟨b,d,det⟩:=pos_data n
  have orient:((s.b:ℝ)*s.c)=(s.a:ℝ)*s.d+1:=by exact_mod_cast det
  have bp:0 < (s.b:ℝ):=by exact_mod_cast b
  have dp:0 < (s.d:ℝ):=by exact_mod_cast d
  have qp:0 < (s.b:ℝ)+s.d:=add_pos bp dp
  have flip:midpoint (registers n) ≤ 0 ↔ takeLeft s:=by rw [←encode_path];exact signed_decision _
  by_cases h:takeLeft s
  · have e:outerDen (registers n)=(s.d:ℤ):=by rw [outerDen,if_pos (flip.mpr h),←encode_path];rfl
    have diff:=mix_difference (p:=(s.a:ℝ)+s.c) (a:=(s.c:ℝ)) (k:= -1) qp dp ht (by nlinarith only [orient])
    rw [if_pos h,outMap,if_pos h,e,Int.cast_natCast]
    change (chart s.right t)-((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d)=span ((s.b+s.d:ℕ):ℝ) (s.d:ℝ) t
    dsimp only [chart,Chart.frac,Box.right];push_cast
    change _=span ((s.b:ℝ)+s.d) (s.d:ℝ) t
    unfold blend at diff
    linarith only [diff]
  · have e:outerDen (registers n)=(s.b:ℤ):=by rw [outerDen,if_neg (fun g=>h (flip.mp g)),←encode_path];rfl
    have diff:=mix_difference (p:=(s.a:ℝ)+s.c) (a:=(s.a:ℝ)) (k:=1) qp bp ht (by nlinarith only [orient])
    rw [if_neg h,outMap,if_neg h,e,Int.cast_natCast]
    change ((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d)-chart s.left (1-t)=span ((s.b+s.d:ℕ):ℝ) (s.b:ℝ) t
    dsimp only [chart,Chart.frac,Box.left];push_cast
    rw [show 1-(1-t)=t by ring,add_comm ((s.a:ℝ)*t),add_comm ((s.b:ℝ)*t)]
    simpa only [blend,one_mul] using diff

private theorem vertical {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    (if takeLeft (path n) then f (outMap n t)-f (medPoint n) else f (medPoint n)-f (outMap n t))=
      f t/(2:ℝ)^(17+n):=by
  let s:=path n
  have scale:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have S:(2:ℝ)^(17+n)=2*(s.m:ℝ):=by rw [scale,show 17+n=(16+n)+1 by omega,pow_succ];push_cast;ring
  have mid:f (medPoint n)*(2:ℝ)^(17+n)=2*(s.j:ℝ)+1:=by rw [med_value hf,div_mul_cancel₀ _ (by positivity)]
  have attained:Jump.Reach (siblingBox n):=⟨_,_,(sibling_shape n).2,(sibling_shape n).1⟩
  change Jump.Reach (if takeLeft s then s.right else s.left) at attained
  by_cases h:takeLeft s
  · have reach:Jump.Reach s.right:=by simpa only [siblingBox,if_pos h] using attained
    have z:=chart_image hf reach ht
    change ((2*s.m:ℕ):ℝ)*f (chart s.right t)=((2*s.j+1:ℕ):ℝ)+f t at z
    push_cast at z
    rw [if_pos h,outMap,if_pos h]
    apply (eq_div_iff (by positivity)).mpr
    rw [sub_mul,mid,S];linear_combination z
  · have reach:Jump.Reach s.left:=by simpa only [siblingBox,if_neg h] using attained
    have z:=chart_image hf reach (show 1-t∈Icc (0:ℝ) 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    change ((2*s.m:ℕ):ℝ)*f (chart s.left (1-t))=((2*s.j:ℕ):ℝ)+f (1-t) at z
    push_cast at z
    rw [hf.2.2.2.1 t ht] at z
    rw [if_neg h,outMap,if_neg h]
    apply (eq_div_iff (by positivity)).mpr
    rw [sub_mul,mid,S];linear_combination -z

theorem coordinate_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    f (outMap n u)=outMap n u ↔
      net f (medDen n) (outerDen (registers n)) (2^(17+n)) u=|f (medPoint n)-medPoint n|:=by
  have hor:=physical n hu
  have vert:=vertical hf n hu
  unfold net
  by_cases dir:takeLeft (path n)
  · rw [if_pos dir] at hor vert
    rw [abs_of_nonneg (sub_nonneg.mpr ((orient_iff hf n).mp dir)),←hor,←vert]
    constructor <;> intro eq <;> linarith only [eq]
  · rw [if_neg dir] at hor vert
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (fun h=>dir ((orient_iff hf n).mpr h))))),←hor,←vert]
    constructor <;> intro eq <;> linarith only [eq]

#print axioms coordinate_iff
end MinkowskiSeparation.Bisection.Excursion



