import BoundedFareyCover
import TwoSidedFiniteCriterion
open private TwoLowerContacts.middle from NativeTwoContacts
open private MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem bracketing_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l r:ℝ}
    (wl:l∈Ioo (5/12:ℝ) (3/7)) (wr:r∈Ioo (5/12:ℝ) (3/7))
    (trap:∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → x∈Ioo l r):
    f l < l ∧ r < f r:=by
  obtain ⟨low,high⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  constructor
  · by_contra! h
    rcases h.lt_or_eq with pos|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by norm_num) (by linarith only [wl.2]) wl.1 (Or.inl ⟨low,pos⟩)
      exact (not_lt_of_ge w.2.le) (trap z ⟨w.1,w.2.trans wl.2⟩ fz).1
    · exact (lt_irrefl l) (trap l wl eq.symm).1
  · by_contra! h
    rcases h.lt_or_eq with neg|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by linarith only [wr.1]) (by norm_num) wr.2 (Or.inl ⟨neg,high⟩)
      exact (not_lt_of_ge w.1.le) (trap z ⟨wr.1.trans w.1,w.2⟩ fz).2
    · exact (lt_irrefl r) (trap r wr eq).2

theorem covers_from_pair {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b c d Q:ℕ}
    (B:Q < b) (D:Q < d) (wl:(a:ℝ)/b∈Ioo (5/12:ℝ) (3/7)) (wr:(c:ℝ)/d∈Ioo (5/12:ℝ) (3/7))
    (trap:∀ x∈Ioo (5/12:ℝ) (3/7),f x=x →
      (a:ℝ)/b < x ∧ x < (c:ℝ)/d ∧ (b:ℝ)^2*(x-(a:ℝ)/b)<1 ∧ (d:ℝ)^2*((c:ℝ)/d-x)<1):
    ∀ dir:Bool,signedCover f Q dir:=by
  have bpos:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  have dpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have ab:a≤b:=by exact_mod_cast (div_le_one bpos).mp (wl.2.le.trans (by norm_num))
  have cd:c≤d:=by exact_mod_cast (div_le_one dpos).mp (wr.2.le.trans (by norm_num))
  obtain ⟨lo,hi⟩:=bracketing_signs hf wl wr (fun x w fx=>⟨(trap x w fx).1,(trap x w fx).2.1⟩)
  intro dir
  apply (signed_cover_iff f Q dir).mpr
  intro x seed
  by_cases fx:f x=x
  · obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
    have wx:x∈Ioo (5/12:ℝ) (3/7):=⟨seed.1.lt_of_ne (fun eq=>by rw [←eq] at fx;linarith only [left,fx]),seed.2.lt_of_ne (fun eq=>by rw [eq] at fx;linarith only [right,fx])⟩
    obtain ⟨L,R,small,tiny⟩:=trap x wx fx
    cases dir with
    | false=>
      refine ⟨.inr (a,b),signed_conditions.mpr ⟨B,ab,?_,L,lo⟩⟩
      rwa [abs_of_pos (sub_pos.mpr L)]
    | true=>
      refine ⟨.inr (c,d),signed_conditions.mpr ⟨D,cd,?_,R,hi⟩⟩
      rwa [abs_of_neg (sub_neg.mpr R),neg_sub]
  · obtain ⟨r,hit⟩:=drift_covers_nonfixed hf ⟨by linarith only [seed.1],by linarith only [seed.2]⟩ fx
    exact ⟨.inl r,hit⟩

theorem parent_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q c d Q:ℕ}
    (qpos:Q < q) (dpos:Q < d) (ratio:q < d) (det:q*c=p*d+1)
    (wl:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) (wr:(c:ℝ)/d∈Ioo (5/12:ℝ) (3/7))
    (trap:∀ x∈Ioo (5/12:ℝ) (3/7),f x=x →
      ((p+c:ℕ):ℝ)/(q+d:ℕ) ≤ x ∧ x < (c:ℝ)/d):
    ∀ dir:Bool,signedCover f Q dir:=by
  have qp:0<q:=by omega
  have dp:0<d:=by omega
  have qR:0<(q:ℝ):=by exact_mod_cast qp
  have dR:0<(d:ℝ):=by exact_mod_cast dp
  have width:=farey_width_real qp dp det
  have next:(q+d)*c=(p+c)*d+1:=by nlinarith only [det]
  have inner:=farey_width_real (add_pos qp dp) dp next
  have first:q*(p+c)=p*(q+d)+1:=by nlinarith only [det]
  have start:=farey_width_real qp (add_pos qp dp) first
  have small (a e:ℕ) (R:0<(a:ℝ)) (S:0<(e:ℝ)) (lt_:a<e):
      (a:ℝ)^2*(1/((a:ℝ)*e))<1:=by
    rw [mul_one_div,div_lt_one (mul_pos R S)]
    have cmp:(a:ℝ)<e:=by exact_mod_cast lt_
    nlinarith only [mul_lt_mul_of_pos_left cmp R]
  apply covers_from_pair hf qpos dpos wl wr
  intro x w fx;obtain ⟨L,R⟩:=trap x w fx
  have W:0<1/((q:ℝ)*(q+d:ℕ)):=by positivity
  refine ⟨by linarith only [start,L,W],R,?_,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show x-(p:ℝ)/q≤1/((q:ℝ)*d) by linarith only [width,R]) (sq_nonneg _))
    exact small q d qR dR ratio
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show (c:ℝ)/d-x≤1/((d:ℝ)*(q+d:ℕ)) by rw [mul_comm (d:ℝ)];linarith only [inner,L]) (sq_nonneg _))
    exact small d (q+d) dR (by positivity) (by omega)

#print axioms bracketing_signs
#print axioms covers_from_pair
#print axioms parent_covers
end MinkowskiSeparation.MixedGrowth.Chords

