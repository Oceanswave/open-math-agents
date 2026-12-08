import DyadicSeedLocalization
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump OMA.S_oeis_a048820 Set

def stepsFrom (a b : ℕ) : Prop := ∀ (f : ℝ → ℝ), IsMinkowskiQuestionMark f → ∀ N J : ℕ,
    a ≤ N → N ≤ b → (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7) →
    1/(2:ℝ)^N ≤ |f ((J:ℝ)/2^N)-(J:ℝ)/2^N|

theorem steps_join {a b c : ℕ} (l : stepsFrom a b) (r : stepsFrom b c) : stepsFrom a c := by
  intro f hf N J lo hi win
  by_cases h:N ≤ b
  · exact l f hf N J lo h win
  · exact r f hf N J (Nat.le_of_not_ge h) hi win

theorem steps_in_gap {s : Box} {h H I : ℕ} (deep : 16 ≤ h) (lock_ : Locked s)
    (hm : s.m=2^h) (L : I*s.b < (2^H)*s.a) (R : (2^H)*s.c < (I+1)*s.d) : stepsFrom h H := by
  intro f hf N J lo hi win
  by_contra! near
  have local_:=seed_for_small_step hf (deep.trans lo) win near
  have bound:J ≤ 2^N:=by
    exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^N)).mp (win.2.trans_le (by norm_num)).le
  exact (not_lt_of_ge (nested_step_exclusion hf lock_ hm L R lo hi bound local_)) near

theorem steps_of_nesting {s t : Box} {h H : ℕ} (deep : 16 ≤ h) (lock_ : Locked s)
    (hm : s.m=2^h) (target : t.m=2^H) (nest : Nested s t) : stepsFrom h H := by
  obtain ⟨_,l,r⟩:=nest
  rw [target] at l r
  exact steps_in_gap deep lock_ hm l r

#print axioms steps_of_nesting
end MinkowskiSeparation.CenterGrowth

