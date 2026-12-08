import RationalDriftArcs
import ContactOrReversal
open private TwoLowerContacts.middle from NativeTwoContacts
open private MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem unique_outward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f) {x t:ℝ}
    (wx:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (wt:t∈Ioo (5/12:ℝ) (3/7)):
    (t < x → f t < t) ∧ (x < t → t < f t):=by
  obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  constructor
  · intro lt
    by_contra! wrong
    rcases wrong.lt_or_eq with pos|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by norm_num) (by linarith only [wt.2]) wt.1 (Or.inl ⟨left,pos⟩)
      exact unique ⟨z,⟨w.1,w.2.trans wt.2⟩,x,wx,w.2.trans lt,fz,fx⟩
    · exact unique ⟨t,wt,x,wx,lt,eq.symm,fx⟩
  · intro lt
    by_contra! wrong
    rcases wrong.lt_or_eq with neg|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by linarith only [wt.1]) (by norm_num) wt.2 (Or.inl ⟨neg,right⟩)
      exact unique ⟨x,wx,z,⟨wt.1.trans w.1,w.2⟩,lt.trans w.1,fx,fz⟩
    · exact unique ⟨x,wx,t,wt,lt,fx,eq⟩

theorem signed_conditions {f:ℝ→ℝ} {x:ℝ} {Q p q:ℕ} {dir:Bool}:
    x∈signedArc f Q dir (p,q) ↔
    Q < q ∧ p≤q ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
    (if dir then x < (p:ℝ)/q ∧ (p:ℝ)/q < f ((p:ℝ)/q)
     else (p:ℝ)/q < x ∧ f ((p:ℝ)/q) < (p:ℝ)/q) := by
  by_cases eligible:Q < q ∧ p≤q
  · have pos:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    have radius (t:ℝ):t<1/(q:ℝ)^2 ↔ (q:ℝ)^2*t<1:=by rw [lt_div_iff₀ (sq_pos_of_pos pos),mul_comm]
    cases dir with
    | false=>
      by_cases h:f ((p:ℝ)/q)<(p:ℝ)/q
      · simp only [signedArc,eligible.1,eligible.2,h,Bool.false_eq_true,if_false,if_true,true_and,and_true,mem_Ioo]
        constructor
        · rintro ⟨a,b⟩;refine ⟨?_,a⟩
          rw [abs_of_pos (sub_pos.mpr a),←radius];linarith only [b]
        · rintro ⟨close,a⟩
          rw [abs_of_pos (sub_pos.mpr a),←radius] at close
          exact ⟨a,by linarith only [close]⟩
      · simp [signedArc,eligible.1,eligible.2,h]
    | true=>
      by_cases h:(p:ℝ)/q<f ((p:ℝ)/q)
      · simp only [signedArc,eligible.1,eligible.2,h,if_true,true_and,and_true,mem_Ioo]
        constructor
        · rintro ⟨a,b⟩;refine ⟨?_,b⟩
          rw [abs_of_neg (sub_neg.mpr b),←radius];linarith only [a]
        · rintro ⟨close,b⟩
          rw [abs_of_neg (sub_neg.mpr b),←radius] at close
          exact ⟨by linarith only [close],b⟩
      · simp [signedArc,eligible.1,eligible.2,h]
  · simp only [signedArc,if_neg eligible,mem_empty_iff_false,false_iff]
    exact fun h=>eligible ⟨h.1,h.2.1⟩

theorem cover_if_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f)
    (Q:ℕ) (dir:Bool) {x:ℝ} (seed:x∈Icc (5/12:ℝ) (3/7)):
    ∃ v:ℚ⊕(ℕ×ℕ),x∈sidedArc f Q dir v:=by
  have u:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨u.1.le,by linarith only [u.2]⟩
  by_cases fx:f x=x
  · obtain ⟨lo,hi⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
    have wx:x∈Ioo (5/12:ℝ) (3/7):=⟨seed.1.lt_of_ne (fun eq=>by rw [←eq] at fx;linarith only [lo,fx]),seed.2.lt_of_ne (fun eq=>by rw [eq] at fx;linarith only [hi,fx])⟩
    obtain ⟨p,q,large,_,wt,good,side⟩:=neighbors_near hf unit (Orbit.left_irrational hf u fx) wx Q dir
    have pos:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    have fit:p≤q:=by exact_mod_cast (div_le_one pos).mp (wt.2.le.trans (by norm_num))
    obtain ⟨left,right⟩:=unique_outward hf unique wx fx wt
    refine ⟨.inr (p,q),signed_conditions.mpr ⟨large,fit,good,?_⟩⟩
    cases dir with
    | false=>exact ⟨side,left side⟩
    | true=>exact ⟨side,right side⟩
  · obtain ⟨r,hit⟩:=drift_covers_nonfixed hf ⟨u.1,by linarith only [u.2]⟩ fx
    exact ⟨.inl r,hit⟩

#print axioms unique_outward
#print axioms signed_conditions
#print axioms cover_if_unique
end MinkowskiSeparation.MixedGrowth.Chords

