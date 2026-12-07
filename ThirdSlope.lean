import CapturedTuple
open private CapturedTuple.bounds from CapturedTuple
namespace MinkowskiLocalSlopes
open Set OMA.S_oeis_a048820

private theorem adverse_point {h : ℝ → ℝ} {x y : ℝ} (ord : x<y) (cont : ContinuousOn h (Icc x y))
    (hx : h x=0) (hy : h y=0) :
    ∃ z∈Icc x y,h z=0 ∧ ∀ δ>0,∃ t∈Icc x y,0 < |t-z| ∧ |t-z| < δ ∧ (t-z)*h t≤0 := by
  by_cases peak : ∃ p∈Icc x y,0<h p
  · obtain ⟨p,hp,pos⟩:=peak
    let zeros:=Icc p y ∩ h ⁻¹' ({0} : Set ℝ)
    have sub : Icc p y ⊆ Icc x y := fun _ ht=>⟨hp.1.trans ht.1,ht.2⟩
    have closed : IsClosed zeros := (cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have co : IsCompact zeros := isCompact_Icc.of_isClosed_subset closed (inter_subset_left)
    obtain ⟨z,hz,hmin⟩:=co.exists_isLeast ⟨y,⟨⟨hp.2,le_rfl⟩,hy⟩⟩
    have zz : h z=0 := hz.2
    have pz : p<z := lt_of_le_of_ne hz.1.1 (by rintro rfl;linarith)
    refine ⟨z,sub hz.1,zz,?_⟩
    intro δ positive
    let step:=min δ (z-p)/2
    have a : 0 < min δ (z-p) := lt_min positive (sub_pos.mpr pz)
    have b:=min_le_left δ (z-p)
    have c:=min_le_right δ (z-p)
    let t:=z-step
    have pt : p≤t := by dsimp [t,step];linarith
    have tz : t<z := by dsimp [t,step];linarith
    have ht : t∈Icc p y := ⟨pt,tz.le.trans hz.1.2⟩
    have good : 0<h t := by
      by_contra! nonpos
      obtain ⟨u,hu,zero⟩:=intermediate_value_Icc' pt (cont.mono (fun v hv=>sub ⟨hv.1,hv.2.trans ht.2⟩)) (show (0:ℝ)∈Icc (h t) (h p) from ⟨nonpos,pos.le⟩)
      have minimal:=hmin (show u∈zeros from ⟨⟨hu.1,hu.2.trans ht.2⟩,zero⟩)
      linarith [hu.2]
    refine ⟨t,sub ht,abs_pos.mpr (sub_ne_zero.mpr tz.ne),?_,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr tz.le) good.le⟩
    rw [abs_of_neg (sub_neg.mpr tz)]
    dsimp [t,step];linarith
  · refine ⟨x,⟨le_rfl,ord.le⟩,hx,?_⟩
    intro δ positive
    let t:=x+min δ (y-x)/2
    have a:=lt_min positive (sub_pos.mpr ord)
    have b:=min_le_left δ (y-x)
    have c:=min_le_right δ (y-x)
    have xt : x<t := by dsimp [t];linarith
    have mem : t∈Icc x y := ⟨xt.le,by dsimp [t];linarith⟩
    have neg : h t≤0 := le_of_not_gt (fun gt=>peak ⟨t,mem,gt⟩)
    refine ⟨t,mem,abs_pos.mpr (sub_ne_zero.mpr xt.ne'),?_,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xt.le) neg⟩
    rw [abs_of_pos (sub_pos.mpr xt)]
    dsimp [t];linarith

noncomputable def curve (t : ℝ) := (4+t)/(12-5*t)

theorem crossing_nine {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (eq : f x=curve x) : x∈Icc (24/55:ℝ) (7/16) := by
  obtain ⟨u,mem,enc⟩:=CapturedTuple.crossing_survives hf ⟨hx.1.le,hx.2.le⟩ eq 9
  have first : CapturedTuple.live 9=[(24,55,7,16,231)] := by decide +kernel
  rw [first,List.mem_singleton] at mem
  subst u
  obtain ⟨l,r⟩:=CapturedTuple.bounds enc
  norm_num at l r
  constructor <;> linarith

private theorem curve_secant {z t : ℝ} (hz : z∈Icc (24/55:ℝ) (7/16)) (ht : t∈Icc (24/55:ℝ) (7/16)) :
    (curve t-curve z)*(t-z) ≤ (1/3)*(t-z)^2 := by
  have a : 157/16≤12-5*t := by linarith [ht.2]
  have b : 157/16≤12-5*z := by linarith [hz.2]
  have pos : 0<(12-5*t)*(12-5*z) := mul_pos (by linarith) (by linarith)
  have lb : 96≤(12-5*t)*(12-5*z) := by nlinarith only [mul_le_mul a b (by norm_num) (by linarith)]
  have id : (curve t-curve z)*((12-5*t)*(12-5*z))=32*(t-z) := by
    have et : curve t*(12-5*t)=4+t := div_mul_cancel₀ _ (by linarith)
    have ez : curve z*(12-5*z)=4+z := div_mul_cancel₀ _ (by linarith)
    linear_combination (12-5*z)*et-(12-5*t)*ez
  apply (mul_le_mul_iff_left₀ pos).mp
  have scale:=mul_le_mul_of_nonneg_right lb (sq_nonneg (t-z))
  linear_combination (t-z)*id + (1/3)*scale

/-- Two crossings force a single crossing with arbitrarily short secants
whose slopes are bounded above by the explicit slope bound of the curve. -/
theorem slow_at_crossing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (ord : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc x y,f z=curve z ∧ ∀ δ>0,∃ t∈Icc x y,0 < |t-z| ∧ |t-z| < δ ∧
      (f t-f z)*(t-z)≤(1/3)*(t-z)^2 := by
  have sub : Icc x y ⊆ Icc (0:ℝ) 1 := fun _ p=>⟨hx.1.le.trans p.1,p.2.trans hy.2.le⟩
  have cont : ContinuousOn curve (Icc x y) := by
    unfold curve
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht;linarith [(sub ht).2]
  obtain ⟨z,mem,eq,all⟩:=adverse_point ord ((hf.1.mono sub).sub cont) (sub_eq_zero.mpr cx) (sub_eq_zero.mpr cy)
  have eqz : f z=curve z := sub_eq_zero.mp eq
  refine ⟨z,mem,eqz,?_⟩
  intro δ dp
  obtain ⟨t,tm,d1,d2,sign⟩:=all δ dp
  refine ⟨t,tm,d1,d2,?_⟩
  change (t-z)*(f t-curve t)≤0 at sign
  rw [eqz]
  have low:=crossing_nine hf hx cx
  have high:=crossing_nine hf hy cy
  have contained : Icc x y ⊆ Icc (24/55:ℝ) (7/16) := fun _ p=>⟨low.1.trans p.1,p.2.trans high.2⟩
  linarith only [sign,curve_secant (contained mem) (contained tm)]
end MinkowskiLocalSlopes

