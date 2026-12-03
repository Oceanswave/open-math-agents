import OMAStatements.S_mo_284119
import Mathlib

/-!
# Two random chords through a point in the unit disk

This reduction leaves two deterministic geometry steps. The radius law,
invariance of two independent directions under a point-dependent shift,
both probability integrals, and the strict comparison are proved below.

For angles x and y measured from the inward ray, the conditional success
test is F(r,x)+F(r,y)<π/2. At each angle in (0,π), the radial derivative is
sin(x)·(r cos(x)+√(1−r² sin²(x))), which is positive for 0<r<1.
The intermediate value theorem gives a pair of directions that succeeds at
r=1/4 and fails at r=1/2. Both inequalities hold on an open set, making
the integrated comparison strict. Reflecting a coordinate and exchanging
the two directions gives the factor of two in the probability integrals.

Numerical quadrature of the displayed integrals gives approximately
0.26406252 for a point uniform in disk area and 0.41424770 for a point
uniform in radius. These approximations are separate from the formal proof.
-/

open OMA.S_mo_284119 Real Set MeasureTheory
open scoped ENNReal
namespace DiskCutLaw
open DiskRadialLaw

theorem radius_meas : Measurable radius := by unfold radius; fun_prop

theorem disk_volume (r : ℝ) : volume (disk r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  have eq : Complex.measurableEquivRealProd ⁻¹' disk r = Metric.closedBall (0:ℂ) r := by
    ext z
    change Real.sqrt (z.re^2+z.im^2) ≤ r ↔ dist z 0 ≤ r
    rw [dist_zero_right,Complex.norm_def]
    simp [Complex.normSq_apply,sq]
  rw [← Complex.volume_preserving_equiv_real_prod.map_eq,Measure.map_apply
    Complex.measurableEquivRealProd.measurable (show MeasurableSet (disk r) from radius_meas measurableSet_Iic),eq,Complex.volume_closedBall]

theorem radial : Measure.map radius areaLaw =
    Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1)) := by
  have fin : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor; simp
  symm
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic, Measure.map_apply radius_meas measurableSet_Iic]
  rw [areaLaw,Measure.smul_apply,Measure.restrict_apply (radius_meas measurableSet_Iic),
    Measure.restrict_apply (Real.continuous_sqrt.measurable measurableSet_Iic)]
  have disks : (radius ⁻¹' Iic t) ∩ disk 1 = disk (min t 1) := by ext; simp [disk]
  rw [disks,disk_volume]
  by_cases ht : 0 ≤ t
  · have eq : (Real.sqrt ⁻¹' Iic t) ∩ Ioo 0 1 = Ioc 0 (t^2) ∩ Ioo 0 1 := by
      ext z; simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioo,mem_Ioc]
      constructor
      · rintro ⟨hs,hz⟩
        exact ⟨⟨hz.1,(Real.sqrt_le_iff.mp hs).2⟩,hz⟩
      · rintro ⟨hs,hz⟩; exact ⟨Real.sqrt_le_iff.mpr ⟨ht,hs.2⟩,hz⟩
    rw [eq]
    have ae : (Ioc (0:ℝ) (t^2) ∩ Ioo 0 1 : Set ℝ) =ᵐ[(volume : Measure ℝ)] (Ioc 0 (min (t^2) 1) : Set ℝ) := by
      filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=1)] with z hz
      change (z ∈ Ioc 0 (t^2) ∩ Ioo 0 1) = (z ∈ Ioc 0 (min (t^2) 1))
      apply propext
      rw [mem_inter_iff,show z∈Ioo (0:ℝ) 1 ↔ z∈Ioc 0 1 from Iff.of_eq hz]
      simp only [mem_Ioc,le_min_iff]; tauto
    rw [measure_congr ae,Real.volume_Ioc,sub_zero]
    have sqmin : min (t^2) 1 = (min t 1)^2 := by
      by_cases h : t≤1
      · rw [min_eq_left h,min_eq_left]; nlinarith
      · rw [min_eq_right (by linarith : 1≤t),min_eq_right (by nlinarith : 1≤t^2)]; norm_num
    rw [sqmin,ENNReal.ofReal_pow (le_min ht zero_le_one)]
    change _ = (ENNReal.ofReal π)⁻¹ * (_ * _)
    have hp : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by simp [← NNReal.coe_real_pi]
    rw [hp,mul_left_comm,ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,mul_one]
  · have em : (Real.sqrt ⁻¹' Iic t) ∩ Ioo 0 1 = ∅ := by
      ext z; simp; intro h; linarith [Real.sqrt_nonneg z]
    simp [em,min_eq_left (by linarith : t≤1), ENNReal.ofReal_of_nonpos (by linarith : t≤0)]

theorem angles (shift : ℝ×ℝ → UnitAddCircle) (hs : Measurable shift) :
    let U := (volume : Measure ℝ).restrict (Ioo 0 1)
    MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
      (radius z.1,shift z.1+(z.2.1 : UnitAddCircle),shift z.1+(z.2.2 : UnitAddCircle)))
      (areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume)) := by
  let U := (volume : Measure ℝ).restrict (Ioo 0 1)
  have rad : MeasurePreserving radius areaLaw (Measure.map Real.sqrt U) := ⟨radius_meas,radial⟩
  have uniform : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle)) U volume := by
    simpa [U,restrict_Ioo_eq_restrict_Ioc] using AddCircle.measurePreserving_mk (1:ℝ) 0
  have shiftLaw (z : ℝ×ℝ) : MeasurePreserving (fun t : ℝ => shift z + (t : UnitAddCircle)) U volume :=
    (measurePreserving_add_left volume (shift z)).comp uniform
  have finiteLaw : IsFiniteMeasure areaLaw := by
    constructor
    rw [areaLaw,Measure.smul_apply,Measure.restrict_apply_univ,disk_volume]
    simp [smul_eq_mul,← NNReal.coe_real_pi,ENNReal.inv_mul_cancel, NNReal.pi_pos.ne']
  apply rad.skew_product (g:=fun z (t : ℝ×ℝ) => (shift z+(t.1 : UnitAddCircle),shift z+(t.2 : UnitAddCircle)))
  · exact ((hs.comp measurable_fst).add (AddCircle.measurable_mk'.comp (measurable_fst.comp measurable_snd))).prodMk
      ((hs.comp measurable_fst).add (AddCircle.measurable_mk'.comp (measurable_snd.comp measurable_snd)))
  · exact Filter.Eventually.of_forall fun z => ((shiftLaw z).prod (shiftLaw z)).map_eq
end DiskCutLaw

open Real Set MeasureTheory OMA.S_mo_284119 OMA.S_mo_284119.DiskCDF
open scoped ENNReal
namespace DiskCutAnalysis

theorem cap_deriv {v : ℝ} (hv : v∈Ioo (-1) 1) : HasDerivAt cap (sqrt (1-v^2)) v := by
  have hp : 0 < 1-v^2 := by nlinarith [mul_pos (sub_pos.mpr hv.2) (show 0 < 1+v by linarith [hv.1])]
  have hs := (Real.hasDerivAt_sqrt hp.ne').comp v ((hasDerivAt_id v).pow 2 |>.const_sub 1)
  have ha := Real.hasDerivAt_arcsin hv.1.ne' hv.2.ne
  convert (((hasDerivAt_id v).mul hs).add ha).div_const 2 using 1 <;> try rfl
  all_goals dsimp
  all_goals
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
    nlinarith [Real.sq_sqrt hp.le]

theorem F_cont : Continuous (fun z : ℝ×ℝ => F z.1 z.2) := by unfold F cap; fun_prop

theorem F_radial_strict {x : ℝ} (hx : x∈Ioo 0 π) : StrictMonoOn (fun r => F r x) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact (F_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hv : r*sin x ∈ Ioo (-1) 1 :=
    ⟨by linarith [mul_pos hr.1 hs], lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (sin_le_one x)) hr.2⟩
  have hh := (cap_deriv hv).comp r ((hasDerivAt_id r).mul_const (sin x))
  have derivF : HasDerivAt (fun t => F t x)
      (sin x*(r*cos x+sqrt (1-(r*sin x)^2))) r := by
    convert ((hasDerivAt_const r (x/2)).add ((((hasDerivAt_id r).pow 2).mul_const (sin x*cos x)).div_const 2)).add hh using 1 <;> try rfl
    all_goals dsimp; ring
  rw [derivF.deriv]
  apply mul_pos hs
  have h2 : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0<1+r)]
  have eid : 1-(r*sin x)^2 = 1-r^2+(r*cos x)^2 := by
    nlinarith [congrArg (fun t : ℝ => r^2*t) (Real.sin_sq_add_cos_sq x)]
  rw [eid]
  have hl : |r*cos x| < sqrt (1-r^2+(r*cos x)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le (r*cos x)]

theorem middle_angle : ∃ x∈Ioo (0:ℝ) (π/2), F (1/4) x < π/4 ∧ π/4 < F (1/2) x := by
  let f := F (3/8)
  have c : Continuous f := F_cont.comp (continuous_const.prodMk continuous_id)
  have h0 : f 0=0 := by simp [f,F,cap]
  have hend : π/4 < f (π/2) := by
    have h := F_radial_strict (x:=π/2) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      (a:=0) (by constructor <;> norm_num) (b:=3/8) (by constructor <;> norm_num) (by norm_num)
    simp [f,F,cap] at h ⊢; linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by linarith [pi_pos] : 0 ≤ π/2) c.continuousOn
    (show π/4 ∈ Icc (f 0) (f (π/2)) from ⟨by linarith [pi_pos,h0],hend.le⟩)
  have hxp : x∈Ioo 0 (π/2) := ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith [pi_pos]),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩
  have mono := F_radial_strict (x:=x) ⟨hxp.1,by linarith [hxp.2,pi_pos]⟩
  refine ⟨x,hxp,?_,?_⟩
  · rw [← he]; apply mono <;> norm_num [mem_Icc]
  · rw [← he]; apply mono <;> norm_num [mem_Icc]

open DiskModel DiskAnswer

theorem strict_chances
    (criterion : ∀ r a b : ℝ, 0≤r → r<1 → 0<a → 0<b → a+b<π →
      (realizesCut r a b ↔ F r a + F r b < π/2)) :
    chance sqrt < chance id := by
  let A (z : Sample) := π*(1-max z.2.1 z.2.2)
  let B (z : Sample) := π*min z.2.1 z.2.2
  let score (f : ℝ → ℝ) (z : Sample) := F (f z.1) (A z) + F (f z.1) (B z)
  let D := {z : Sample | z∈cube ∧ z.2.1≠z.2.2}
  have bounds {z : Sample} (hz : z∈D) : 0<A z ∧ 0<B z ∧ A z + B z < π := by
    obtain ⟨⟨hu,hv,hw⟩,hne⟩ := hz
    change _ ∈ Ioo 0 1 at hv hw
    dsimp [A,B]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le,min_eq_left h.le]
      exact ⟨mul_pos pi_pos (sub_pos.mpr hw.2),mul_pos pi_pos hv.1,
        by nlinarith [mul_pos pi_pos (sub_pos.mpr h)]⟩
    · rw [max_eq_left h.le,min_eq_right h.le]
      exact ⟨mul_pos pi_pos (sub_pos.mpr hv.2),mul_pos pi_pos hw.1,
        by nlinarith [mul_pos pi_pos (sub_pos.mpr h)]⟩
  have domain : IsOpen D := (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have cont (f : ℝ→ℝ) (hf : Continuous f) : Continuous (score f) := by
    have ca : Continuous A := by dsimp [A]; fun_prop
    have cb : Continuous B := by dsimp [B]; fun_prop
    exact (F_cont.comp ((hf.comp continuous_fst).prodMk ca)).add (F_cont.comp ((hf.comp continuous_fst).prodMk cb))
  have event (f : ℝ→ℝ) (hf : MapsTo f (Ioo 0 1) (Ioo 0 1)) :
      physicalEvent f = D ∩ {z | score f z < π/2} := by
    ext z
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    by_cases hd : z ∈ D
    · obtain ⟨ha,hb,hab⟩ := bounds hd
      have hr := hf hd.1.1
      exact ⟨fun h => ⟨hd,(criterion _ _ _ hr.1.le hr.2 ha hb hab).mp h.2.2⟩,
        fun h => ⟨hd.1,hd.2,(criterion _ _ _ hr.1.le hr.2 ha hb hab).mpr h.2⟩⟩
    · exact ⟨fun h => (hd ⟨h.1,h.2.1⟩).elim, fun h => (hd h.1).elim⟩
  have hm : MapsTo sqrt (Ioo 0 1) (Ioo 0 1) := fun r hr =>
    ⟨Real.sqrt_pos.mpr hr.1,by simpa using Real.sqrt_lt_sqrt hr.1.le hr.2⟩
  let E := D ∩ {z | score sqrt z < π/2}
  let V := D ∩ {z | score id z < π/2}
  let W := V ∩ {z | π/2 < score sqrt z}
  have sub : E ⊆ V := by
    rintro z ⟨hz,hl⟩
    have hu : z.1∈Ioo 0 1 := hz.1.1
    have hs := hm hu
    have hle : z.1 ≤ sqrt z.1 := by nlinarith [Real.sq_sqrt hu.1.le, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
    obtain ⟨ha,hb,hab⟩ := bounds hz
    have mono {x : ℝ} (hx : x∈Ioo 0 π) := (F_radial_strict hx).monotoneOn
      (a:=z.1) ⟨hu.1.le,hu.2.le⟩ (b:=sqrt z.1) ⟨hs.1.le,hs.2.le⟩ hle
    exact ⟨hz,lt_of_le_of_lt (add_le_add (mono ⟨ha,by linarith⟩) (mono ⟨hb,by linarith⟩)) hl⟩
  have opV : IsOpen V := domain.inter (isOpen_lt (cont id continuous_id) continuous_const)
  have opW : IsOpen W := opV.inter (isOpen_lt continuous_const (cont sqrt continuous_sqrt))
  have neW : W.Nonempty := by
    obtain ⟨x,hx,hlo,hhi⟩ := middle_angle
    let z : Sample := (1/4,1-x/π,x/π)
    have ht : 0 < x/π := div_pos hx.1 pi_pos
    have ht' : x/π < 1/2 := (div_lt_iff₀ pi_pos).2 (by linarith [hx.2])
    have h : x/π < 1-x/π := by linarith
    have aa : A z = x := by dsimp [A,z]; rw [max_eq_left h.le]; field_simp; ring
    have bb : B z = x := by dsimp [B,z]; rw [min_eq_right h.le]; field_simp
    have inD : z∈D := by
      exact ⟨⟨⟨by norm_num [z],by norm_num [z]⟩,⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩,
        ⟨ht,by dsimp [z]; linarith⟩⟩,h.ne'⟩
    have sr : sqrt (1/4:ℝ)=1/2 := by norm_num
    refine ⟨z,⟨inD,?_⟩,?_⟩
    · change F (1/4) (A z) + F (1/4) (B z) < π/2
      rw [aa,bb]; linarith
    · change π/2 < F (sqrt (1/4)) (A z) + F (sqrt (1/4)) (B z)
      rw [sr,aa,bb]; linarith
  have fCube : (volume : Measure Sample) cube < ⊤ := by
    simp [cube,Measure.volume_eq_prod,Measure.prod_prod]
  have fV : volume V ≠ ⊤ := (lt_of_le_of_lt (measure_mono (fun _ h => h.1.1 : V ⊆ cube)) fCube).ne
  have fE : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub) fV.lt_top).ne
  have fW : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left) fV.lt_top).ne
  have pos := ENNReal.toReal_pos (opW.measure_pos volume neW).ne' fW
  have disj : Disjoint E W := Set.disjoint_left.mpr fun z he hw => (not_lt_of_gt (show score sqrt z < π/2 from he.2)) hw.2
  have bound := measureReal_mono (μ:=volume) (union_subset sub (inter_subset_left (t:={z | π/2 < score sqrt z}))) fV
  rw [measureReal_union disj opW.measurableSet fE fW] at bound
  change volume.real E + volume.real W ≤ volume.real V at bound
  change 0 < volume.real W at pos
  unfold chance
  rw [event sqrt hm,event id (fun _ h => h)]
  change volume.real E < volume.real V
  linarith

theorem chance_integral
    (criterion : ∀ r a b : ℝ, 0≤r → r<1 → 0<a → 0<b → a+b<π →
      (realizesCut r a b ↔ F r a + F r b < π/2))
    (f : ℝ → ℝ) (hf : Continuous f) (hr : MapsTo f (Ioo 0 1) (Ioo 0 1)) :
    chance f = integralValue f := by
  classical
  let J := Ioo (0:ℝ) 1
  let C := {z : Sample | F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2}
  let S := C ∩ cube
  let T : Sample → Sample := fun z => (z.1,1-z.2.1,z.2.2)
  let swap : Sample → Sample := fun z => (z.1,z.2.2,z.2.1)
  have cOpen : IsOpen C := by
    apply isOpen_lt _ continuous_const
    exact (F_cont.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
      (F_cont.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
  have mc : MeasurableSet cube := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have ms := cOpen.measurableSet.inter mc
  have fc : volume cube < ⊤ := by simp [cube,Measure.volume_eq_prod,Measure.prod_prod]
  have fs : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) fc).ne
  have preserve : MeasurePreserving T := by
    have neg : MeasurePreserving (fun t : ℝ => -t) := Measure.measurePreserving_neg _
    have flip : MeasurePreserving (fun t : ℝ => 1-t) := by
      simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume (1:ℝ)).comp neg
    exact (MeasurePreserving.id volume).prod (flip.prod (MeasurePreserving.id volume))
  have pswap : MeasurePreserving swap := (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have inside {u x y : ℝ} (h : (u,x,y) ∈ S) : x+y<1 := by
    obtain ⟨hF,hu,hx,hy⟩ := h
    change F (f u) (π*x) + F (f u) (π*y) < π/2 at hF
    have lo {t : ℝ} (ht : t∈Ioo 0 1) : π*t/2 ≤ F (f u) (π*t) := by
      have mono := F_radial_strict (x:=π*t) ⟨mul_pos pi_pos ht.1,by nlinarith [mul_pos pi_pos (sub_pos.mpr ht.2)]⟩
      simpa [F,cap] using mono.monotoneOn (a:=0) ⟨le_rfl,zero_le_one⟩ (b:=f u) ⟨(hr hu).1.le,(hr hu).2.le⟩ (hr hu).1.le
    have ex := lo hx; have ey := lo hy
    by_contra! hn; nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hn)]
  have half {u x y : ℝ} :
      (u,1-x,y)∈S ↔ (u,x,y)∈physicalEvent f ∧ y<x := by
    have geom (hu : u∈J) (hx : x∈J) (hy : y∈J) (h : y<x) :=
      criterion (f u) (π*(1-x)) (π*y) (hr hu).1.le (hr hu).2
        (mul_pos pi_pos (sub_pos.mpr hx.2)) (mul_pos pi_pos hy.1)
        (by nlinarith [mul_pos pi_pos (sub_pos.mpr h)])
    constructor
    · intro he
      have hxy : y<x := by linarith [inside he]
      obtain ⟨hv,hu,hx,hy⟩ := he
      have xx : x∈J := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      refine ⟨⟨⟨hu,xx,hy⟩,hxy.ne',?_⟩,hxy⟩
      change realizesCut (f u) (π*(1-max x y)) (π*min x y)
      rw [max_eq_left hxy.le,min_eq_right hxy.le]
      exact (geom hu xx hy hxy).mpr hv
    · rintro ⟨⟨⟨hu,hx,hy⟩,_,hg⟩,hxy⟩
      change realizesCut (f u) (π*(1-max x y)) (π*min x y) at hg
      rw [max_eq_left hxy.le,min_eq_right hxy.le] at hg
      exact ⟨(geom hu hx hy hxy).mp hg,hu,⟨by linarith [hx.2],by linarith [hx.1]⟩,hy⟩
  have exchange {u x y : ℝ} : (u,y,x)∈physicalEvent f ↔ (u,x,y)∈physicalEvent f := by
    simp only [physicalEvent,cube,Set.mem_ofPred_eq,Set.mem_prod]
    rw [max_comm y x,min_comm y x,(ne_comm : y≠x ↔ x≠y)]; tauto
  have halves : physicalEvent f = (T ⁻¹' S) ∪ ((T ∘ swap) ⁻¹' S) := by
    ext ⟨u,x,y⟩
    change _ ↔ (u,1-x,y)∈S ∨ (u,1-y,x)∈S
    rw [half,half,exchange (u:=u) (x:=x) (y:=y)]
    constructor
    · intro he
      rcases lt_or_gt_of_ne he.2.1 with h|h
      · exact Or.inr ⟨he,h⟩
      · exact Or.inl ⟨he,h⟩
    · tauto
  have disj : Disjoint (T ⁻¹' S) ((T ∘ swap) ⁻¹' S) := by
    apply Set.disjoint_left.mpr
    rintro ⟨u,x,y⟩ hx hy
    exact ((half.mp hx).2).asymm (half.mp hy).2
  have mp2 := preserve.comp pswap
  have doubled : chance f = 2*volume.real S := by
    rw [chance,halves,measureReal_union disj (mp2.measurable ms)
      (by rw [preserve.measure_preimage ms.nullMeasurableSet]; exact fs)
      (by rw [mp2.measure_preimage ms.nullMeasurableSet]; exact fs),
      preserve.measureReal_preimage ms.nullMeasurableSet,mp2.measureReal_preimage ms.nullMeasurableSet,two_mul]
  rw [doubled,integralValue]
  congr 1
  let U := (volume : Measure ℝ).restrict J
  have fu : IsFiniteMeasure U := by constructor; simp [U,J]
  let M := U.prod (U.prod U)
  have mEq : M = volume.restrict cube := by
    dsimp [M,U,J,cube]; rw [Measure.prod_restrict,Measure.prod_restrict]; rfl
  have mC : M.real C = volume.real S := by
    simp only [measureReal_def,mEq,Measure.restrict_apply cOpen.measurableSet]; rfl
  rw [← mC,← integral_indicator_one cOpen.measurableSet]
  let g := C.indicator (fun _ => (1:ℝ))
  have ig : Integrable g M := (integrable_const _).indicator cOpen.measurableSet
  change (∫ z, g z ∂U.prod (U.prod U)) = _
  rw [integral_prod g ig]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  have iu : Integrable (fun t : ℝ×ℝ => g (u,t)) (U.prod U) := by
    have e : (fun t : ℝ×ℝ => g (u,t)) = ((fun t => (u,t)) ⁻¹' C).indicator (fun _ => (1:ℝ)) := rfl
    rw [e]; exact (integrable_const _).indicator ((measurable_const.prodMk measurable_id) cOpen.measurableSet)
  change (∫ t, g (u,t) ∂U.prod U) = _
  rw [integral_prod _ iu]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp [g,C,Set.indicator]
end DiskCutAnalysis

namespace OMA.R_mo_284119_R1
open S_mo_284119 S_mo_284119.DiskWedge S_mo_284119.DiskOtherPieces S_mo_284119.DiskCDF
open S_mo_284119.DiskAnswer Real Set MeasureTheory

/-- The face-area characterization for a nondegenerate tetrahedron. -/
def H1 : Prop := ∀ a b c d : ℝ, TetraAreas.Realizes a b c d ↔
  0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c

/-- Planar disk geometry only. The inward piece has the stated sector area.
The pieces sum to the disk area, and each of the three other pieces is
strictly smaller than half the disk. -/
def H2 : Prop := ∀ r a b : ℝ, 0≤r → r<1 → 0<a → 0<b → a+b<π →
  let A := volume.real (inwardWedge r a b)
  let B := volume.real (upperPiece r a b)
  let C := volume.real (lowerPiece r a b)
  let D := volume.real (oppositePiece r a b)
  A = F r a + F r b ∧ A+B+C+D = π ∧ 0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ B<π/2 ∧ C<π/2 ∧ D<π/2

theorem main : H1 → H2 → type_of% @OMA.S_mo_284119.main := by
  intro faces planar
  have criterion (r a b : ℝ) (h0 : 0≤r) (h1 : r<1) (ha : 0<a) (hb : 0<b) (hab : a+b<π) :
      realizesCut r a b ↔ F r a + F r b < π/2 := by
    obtain ⟨area,total,hA,hB,hC,hD,smallB,smallC,smallD⟩ := planar r a b h0 h1 ha hb hab
    unfold realizesCut
    rw [faces]
    constructor
    · intro h; linarith [h.2.2.2.2.1]
    · intro h
      exact ⟨hA,hB,hC,hD,by linarith,by linarith,by linarith,by linarith⟩
  have hs : MapsTo sqrt (Ioo 0 1) (Ioo 0 1) := fun _ h =>
    ⟨Real.sqrt_pos.mpr h.1,by simpa using Real.sqrt_lt_sqrt h.1.le h.2⟩
  exact ⟨faces,criterion,DiskCutLaw.radial,DiskCutLaw.angles,
    DiskCutAnalysis.chance_integral criterion sqrt Real.continuous_sqrt hs,
    DiskCutAnalysis.chance_integral criterion id continuous_id (fun _ h => h),
    DiskCutAnalysis.strict_chances criterion⟩
end OMA.R_mo_284119_R1
