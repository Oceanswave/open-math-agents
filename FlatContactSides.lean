import UniqueContactSlope
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

def flatSides (f:ℝ→ℝ) (x:ℝ):Prop:=∀ ε:ℝ,0 < ε → ∀ δ:ℝ,0 < δ →
  (∃ l∈Ioo (x-δ) x,|f l-l| < ε*(x-l)) ∧ (∃ r∈Ioo x (x+δ),|f r-r| < ε*(r-x))

theorem peak_flat_sides {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (irr:Irrational x) (nd:Nondyadic x)
    (peak:IsLocalMax (fun t=>f t-t) x):flatSides f x:=by
  intro ε ep δ dp
  let η:=min ε (1/2)
  have hp:0 < η:=lt_min ep (by norm_num)
  have small:η ≤ ε:=min_le_left .. 
  have half:η ≤ 1/2:=min_le_right ..
  have one:IsLocalMax (fun t=>f t-1*t) x:=by simpa only [one_mul] using peak
  have near:Ioo (x-δ) (x+δ)∈𝓝 x:=Ioo_mem_nhds (by linarith) (by linarith)
  constructor
  · by_contra! missing
    have other:IsLocalMax (fun t=>f t-(1+η)*t) x:=by
      filter_upwards [near,peak] with t range_ p
      change f t-t ≤ f x-x at p
      change f t-(1+η)*t ≤ f x-(1+η)*x
      rw [fx] at p ⊢
      by_cases lt:t < x
      · have h:=missing t ⟨range_.1,lt⟩
        rw [abs_of_nonpos (by linarith only [p])] at h
        nlinarith only [h,mul_le_mul_of_nonneg_right small (sub_nonneg.mpr lt.le)]
      · nlinarith only [p,mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt lt))]
    have eq:=max_support_unique hf unit fx irr nd (by norm_num : (0:ℝ) < 1) (by linarith) one other
    linarith
  · by_contra! missing
    have other:IsLocalMax (fun t=>f t-(1-η)*t) x:=by
      filter_upwards [near,peak] with t range_ p
      change f t-t ≤ f x-x at p
      change f t-(1-η)*t ≤ f x-(1-η)*x
      rw [fx] at p ⊢
      by_cases lt:x < t
      · have h:=missing t ⟨lt,range_.2⟩
        rw [abs_of_nonpos (by linarith only [p])] at h
        nlinarith only [h,mul_le_mul_of_nonneg_right small (sub_nonneg.mpr lt.le)]
      · nlinarith only [p,mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt lt))]
    have eq:=max_support_unique hf unit fx irr nd (by norm_num : (0:ℝ) < 1) (by linarith) one other
    linarith

theorem lower_contact_flat {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):flatSides f x:=by
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have irr:=Orbit.left_irrational hf half fx
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  rcases contact with peak|valley
  · exact peak_flat_sides hf ⟨dom.1,by linarith [half.2]⟩ fx irr nd peak
  obtain ⟨l,r⟩:=Bisection.mem_cell.mp (Bisection.lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l r
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
  have mirrored:=reflected_maximum hf wide fx valley
  have fr:f (1-x)=1-x:=by rw [hf.2.2.2.1 x dom,fx]
  have ir:Irrational (1-x):=by simpa using irr.ratCast_sub 1
  have unit:1-x∈Ico (0:ℝ) 1:=⟨by linarith [half.2],by linarith [half.1]⟩
  have back:=peak_flat_sides hf unit fr ir (nondyadic_reflect dom.1 nd) mirrored
  intro ε ep δ dp
  let d:=min δ (1/4)
  obtain ⟨⟨u,wu,hu⟩,⟨v,wv,hv⟩⟩:=back ε ep d (lt_min dp (by norm_num))
  have d1:d≤δ:=min_le_left ..
  have d2:d≤1/4:=min_le_right ..
  have sym (s:ℝ) (inside:s∈Icc (0:ℝ) 1):|f (1-s)-(1-s)|=|f s-s|:=by
    rw [hf.2.2.2.1 s inside,show 1-f s-(1-s)= -(f s-s) by ring,abs_neg]
  refine ⟨⟨1-v,⟨by linarith [wv.2],by linarith [wv.1]⟩,?_⟩,⟨1-u,⟨by linarith [wu.2],by linarith [wu.1]⟩,?_⟩⟩
  · rw [sym v ⟨by linarith [wv.1,wide.2],by linarith [wv.2,wide.1]⟩]
    convert hv using 1 <;> ring
  · rw [sym u ⟨by linarith [wu.1,wide.2],by linarith [wu.2,wide.1]⟩]
    convert hu using 1 <;> ring
#print axioms peak_flat_sides
#print axioms lower_contact_flat
end MinkowskiSeparation.MixedGrowth.Chords

