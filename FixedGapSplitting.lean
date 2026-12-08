import SevenLevelFixedHoles
import NearestFixedSigns
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem sample_drift_between {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k:ℕ} {c:ℝ} (cp:0≤c)
    (sample:∀ n i:ℕ,i < 2^n → ∃ j:ℕ,j≤2^k ∧ c/(2:ℝ)^n≤|f (point (n+k) (2^k*i+j))-point (n+k) (2^k*i+j)|)
    {a b:ℝ} (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a < b) (fa:f a=a) (fb:f b=b):
    ∃ r:ℚ,(r:ℝ)∈Ioo a b ∧ f (r:ℝ)∈Ioo a b ∧ (b-a)*c/4≤|f (r:ℝ)-(r:ℝ)|:=by
  obtain ⟨n,i,fit,lo,hi,wide⟩:=dyadic_inner_interval ua.1 ub.2 ab
  obtain ⟨j,cap,disp⟩:=sample n i fit
  have sz:2^k*i+j≤2^(n+k):=by
    rw [pow_add,mul_comm (2^n)]
    calc 2^k*i+j≤2^k*i+2^k:=by omega
         _=2^k*(i+1):=by ring
         _≤2^k*2^n:=Nat.mul_le_mul_left _ fit
  let t:=point (n+k) (2^k*i+j)
  obtain ⟨unit,val_⟩:=mesh_value hf sz
  have H:0<(2:ℝ)^n:=by positivity
  have K:0<(2:ℝ)^k:=by positivity
  have inside:f t∈Ioo a b:=by
    rw [show f t= _ from val_,pow_add]
    push_cast
    have J:0≤(j:ℝ):=by positivity
    have C:(j:ℝ)≤(2:ℝ)^k:=by exact_mod_cast cap
    have L:=mul_lt_mul_of_pos_left ((lt_div_iff₀ H).mp lo) K
    have R:=mul_lt_mul_of_pos_left ((div_lt_iff₀ H).mp hi) K
    exact ⟨(lt_div_iff₀ (mul_pos H K)).mpr (by linarith only [J,L]),(div_lt_iff₀ (mul_pos H K)).mpr (by linarith only [C,R])⟩
  have w:t∈Ioo a b:=by
    constructor
    · by_contra! order_
      have h:=Orbit.increasing hf unit ua order_
      rw [fa] at h;exact (not_le_of_gt inside.1) h
    · by_contra! order_
      have h:=Orbit.increasing hf ub unit order_
      rw [fb] at h;exact (not_le_of_gt inside.2) h
  let v:=vertex (n+k) (2^k*i+j)
  let q:ℚ:=(v.1:ℚ)/v.2
  have eq:(q:ℝ)=t:=by dsimp[q,t,v,point];push_cast;rfl
  refine ⟨q,eq ▸ w,eq ▸ inside,?_⟩
  rw [eq]
  apply le_trans _ disp
  calc (b-a)*c/4≤(4/(2:ℝ)^n)*c/4:=by gcongr
       _=c/(2:ℝ)^n:=by ring

theorem seven_rational_hole {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a < b) (fa:f a=a) (fb:f b=b):
    ∃ l u:ℚ,a < (l:ℝ) ∧ (u:ℝ) < b ∧ (341/15360:ℝ)*(b-a)≤(u:ℝ)-l ∧ ∀ x∈Ioo (l:ℝ) (u:ℝ),f x≠x:=by
  obtain ⟨r,wr,wi,gap⟩:=sample_drift_between (k:=7) (c:=341/3840) hf (by norm_num) (seven_drift_vertex hf) ua ub ab fa fb
  have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨ua.1.trans wr.1.le,wr.2.le.trans ub.2⟩
  obtain ⟨s,eq⟩:=rational_value hf unit
  have avoid (x:ℝ) (w:x∈Ioo a b) (hit:x∈driftArc f r):f x≠x:=fun fx=>
    fixed_outside_drift hf ⟨ua.1.trans w.1.le,w.2.le.trans ub.2⟩ fx r hit
  have size:(341/15360:ℝ)*(b-a)≤|f (r:ℝ)-(r:ℝ)|:=by linarith only [gap]
  by_cases up:(r:ℝ)≤f r
  · rw [abs_of_nonneg (sub_nonneg.mpr up)] at size
    refine ⟨r,s,wr.1,eq ▸ wi.2,eq ▸ size,?_⟩
    intro x w;rw [eq] at w
    apply avoid x ⟨wr.1.trans w.1,w.2.trans wi.2⟩
    rw [driftArc,if_pos unit];exact Or.inl w
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge up)),neg_sub] at size
    refine ⟨s,r,eq ▸ wi.1,wr.2,eq ▸ size,?_⟩
    intro x w;rw [eq] at w
    apply avoid x ⟨wi.1.trans w.1,w.2.trans wr.2⟩
    rw [driftArc,if_pos unit];exact Or.inr w

theorem fixed_gap_split {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a≤b) (fa:f a=a) (fb:f b=b):
    ∃ l u:ℝ,l∈Icc a b ∧ u∈Icc a b ∧ f l=l ∧ f u=u ∧
      (341/15360:ℝ)*(b-a)≤u-l ∧ ∀ x∈Icc a b,f x=x → x≤l ∨ u≤x:=by
  rcases ab.eq_or_lt with eq|lt
  · subst b
    exact ⟨a,a,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,fa,fa,by simp,fun _ w _=>Or.inl w.2⟩
  obtain ⟨p,q,ap,qb,gap,avoid⟩:=seven_rational_hole hf ua ub lt fa fb
  have pq:(p:ℝ) < (q:ℝ):=by linarith only [gap,lt]
  obtain ⟨l,wl,greatest⟩:=(compact_zeros hf ua.1 (pq.le.trans (qb.le.trans ub.2))).exists_isGreatest
    (show (Icc a (p:ℝ) ∩ {x:ℝ|f x=x}).Nonempty from ⟨a,⟨le_rfl,ap.le⟩,fa⟩)
  obtain ⟨u,wu,least⟩:=(compact_zeros hf (ua.1.trans (ap.le.trans pq.le)) ub.2).exists_isLeast
    (show (Icc (q:ℝ) b ∩ {x:ℝ|f x=x}).Nonempty from ⟨b,⟨qb.le,le_rfl⟩,fb⟩)
  refine ⟨l,u,⟨wl.1.1,wl.1.2.trans (pq.le.trans qb.le)⟩,⟨ap.le.trans (pq.le.trans wu.1.1),wu.1.2⟩,wl.2,wu.2,by linarith only [gap,wl.1.2,wu.1.1],?_⟩
  intro x w fx
  by_cases left:x≤p
  · exact Or.inl (greatest ⟨⟨w.1,left⟩,fx⟩)
  · have right:(q:ℝ)≤x:=by by_contra! small;exact avoid x ⟨lt_of_not_ge left,small⟩ fx
    exact Or.inr (least ⟨⟨right,w.2⟩,fx⟩)

#print axioms sample_drift_between
#print axioms seven_rational_hole
#print axioms fixed_gap_split
end MinkowskiSeparation.MixedGrowth.Chords

