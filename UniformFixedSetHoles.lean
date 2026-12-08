import QuarterGapRigidity
import DyadicInteriorScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem quarter_drift_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i:ℕ) (fit:i < 2^n):
    ∃ j:ℕ,j≤4 ∧ 1/(16*(2:ℝ)^n)≤|f (point (n+2) (4*i+j))-point (n+2) (4*i+j)|:=by
  let t:=fun j:ℕ=>point (n+2) (4*i+j)
  let H:ℝ:=(2:ℝ)^n
  have hp:0<H:=by dsimp[H];positivity
  have images (j:ℕ) (cap:j≤4):f (t j)=(i:ℝ)/H+j/(4*H):=by
    have sz:4*i+j≤2^(n+2):=by rw [pow_add];norm_num;omega
    rw [(mesh_value hf sz).2,pow_add]
    change (↑(4*i+j):ℝ)/((2:ℝ)^n*2^2)=(i:ℝ)/(2:ℝ)^n+j/(4*(2:ℝ)^n)
    push_cast;ring
  have test:=quarter_drift_test (u:=t 0) (v:=t 1) (w:=t 3) (z:=t 4) (y:=(i:ℝ)/H) (one_div_pos.mpr hp) (quarter_spatial_shape n i fit)
  change ∃ j:ℕ,j≤4 ∧ 1/(16*H)≤|f (t j)-t j|
  rcases test with a|a|a|a
  · refine ⟨0,by decide,?_⟩;rw [images 0 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨1,by decide,?_⟩;rw [images 1 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨3,by decide,?_⟩;rw [images 3 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨4,by decide,?_⟩;rw [images 4 (by decide)];norm_num
    convert a using 2 <;> field_simp <;> ring

theorem fixed_interval_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ r:ℚ,(r:ℝ)∈Ioo a b ∧ f (r:ℝ)∈Ioo a b ∧ (b-a)/64≤|f (r:ℝ)-(r:ℝ)|:=by
  obtain ⟨n,i,fit,lo,hi,wide⟩:=dyadic_inner_interval ua.1 ub.2 ab
  obtain ⟨j,cap,disp⟩:=quarter_drift_vertex hf n i fit
  have sz:4*i+j≤2^(n+2):=by rw [pow_add];norm_num;omega
  let t:=point (n+2) (4*i+j)
  obtain ⟨unit,val_⟩:=mesh_value hf sz
  have H:0<(2:ℝ)^n:=by positivity
  have inside:f t∈Ioo a b:=by
    rw [show f t= _ from val_,pow_add]
    push_cast
    have J:0≤(j:ℝ):=by positivity
    have C:(j:ℝ)≤4:=by exact_mod_cast cap
    have L: a*(2:ℝ)^n < (i:ℝ) :=(lt_div_iff₀ H).mp lo
    have R:(i:ℝ)+1 < b*2^n :=(div_lt_iff₀ H).mp hi
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith only [J,L]),(div_lt_iff₀ (by positivity)).mpr (by linarith only [C,R])⟩
  have w:t∈Ioo a b:=by
    constructor
    · by_contra! order_
      have h:=Orbit.increasing hf unit ua order_
      rw [fa] at h;exact (not_le_of_gt inside.1) h
    · by_contra! order_
      have h:=Orbit.increasing hf ub unit order_
      rw [fb] at h;exact (not_le_of_gt inside.2) h
  let v:=vertex (n+2) (4*i+j)
  let q:ℚ:=(v.1:ℚ)/v.2
  have eq:(q:ℝ)=t:=by dsimp[q,t,v,point];push_cast;rfl
  refine ⟨q,eq ▸ w,eq ▸ inside,?_⟩
  rw [eq]
  apply le_trans _ disp
  calc (b-a)/64≤(4/(2:ℝ)^n)/64:=by gcongr
       _ = 1/(16*(2:ℝ)^n):=by ring

theorem uniform_fixed_hole {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ u v:ℚ,a < (u:ℝ) ∧ (v:ℝ) < b ∧ (b-a)/64≤(v:ℝ)-u ∧
      ∀ x∈Ioo (u:ℝ) (v:ℝ),f x≠x:=by
  obtain ⟨r,wr,wi,gap⟩:=fixed_interval_drift hf ua ub ab fa fb
  have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨ua.1.trans wr.1.le,wr.2.le.trans ub.2⟩
  obtain ⟨s,eq⟩:=rational_value hf unit
  have avoid (x:ℝ) (w:x∈Ioo a b) (hit:x∈driftArc f r):f x≠x:=fun fx=>
    fixed_outside_drift hf ⟨ua.1.trans w.1.le,w.2.le.trans ub.2⟩ fx r hit
  by_cases up:(r:ℝ)≤f r
  · rw [abs_of_nonneg (sub_nonneg.mpr up)] at gap
    refine ⟨r,s,wr.1,eq ▸ wi.2,eq ▸ gap,?_⟩
    intro x w;rw [eq] at w
    apply avoid x ⟨wr.1.trans w.1,w.2.trans wi.2⟩
    rw [driftArc,if_pos unit];exact Or.inl w
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge up)),neg_sub] at gap
    refine ⟨s,r,eq ▸ wi.1,wr.2,eq ▸ gap,?_⟩
    intro x w;rw [eq] at w
    apply avoid x ⟨wi.1.trans w.1,w.2.trans wr.2⟩
    rw [driftArc,if_pos unit];exact Or.inr w

#print axioms quarter_drift_vertex
#print axioms fixed_interval_drift
#print axioms uniform_fixed_hole
end MinkowskiSeparation.MixedGrowth.Chords

