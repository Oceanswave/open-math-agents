import CanonicalEndpointErrors
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

theorem paired_small {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n:ℕ} {s:Bool}
    (ratio:unbalanced (registers n) s) (small:¬strong n):
    displacement f n s < 3/5 ∧
      min (displacement f n s) (displacement f n (!s)) < 15/26 ∧
      (6*(frame s (registers n)).1 ≤ (frame s (registers n)).2.1 → displacement f n s < 1/2):=by
  obtain ⟨a,h,b⟩:=small_endpoint_at_switch small ratio
  have same:=error_register hf n s
  have flip:=error_register hf n (!s)
  have opp (v:Registers):((frame (!s) v).1,(frame (!s) v).2.2.1)=((frame s v).2.1,(frame s v).2.2.2):=by cases s <;> rfl
  obtain ⟨qeq,heq⟩:=Prod.mk.inj (opp (registers n))
  rw [qeq,heq] at flip
  let M:ℝ:=2^(16+n)
  have pos:0<M:=by dsimp [M];positivity
  have convert_bound (u:ℝ) (t c:ℝ) (tp:0<t) (z:(t:ℝ)*(M*u)<c*M):u<(c:ℝ)/t:=by
    apply (lt_div_iff₀ tp).mpr
    apply lt_of_mul_lt_mul_left (a:=M) (by nlinarith only [z]) pos.le
  refine ⟨convert_bound _ 5 3 (by norm_num) (by dsimp [M];rw [same,←mul_assoc];exact_mod_cast a),?_,?_⟩
  · rcases h with L|R
    · apply lt_of_le_of_lt (min_le_left _ _) (convert_bound _ 26 15 (by norm_num) ?_)
      dsimp only [M];rw [same,←mul_assoc];exact_mod_cast L
    · apply lt_of_le_of_lt (min_le_right _ _) (convert_bound _ 26 15 (by norm_num) ?_)
      dsimp only [M];rw [flip,←mul_assoc];exact_mod_cast R
  · intro six
    apply convert_bound _ 2 1 (by norm_num)
    dsimp only [M];rw [same,one_mul,←mul_assoc];exact_mod_cast b six

theorem rational_endpoint_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (check:∀ n:ℕ,5715804<16+n → ∀ s:Bool,unbalanced (registers n) s → goesLeft n≠s →
      3/5 ≤ displacement f n s ∨ 15/26 ≤ min (displacement f n s) (displacement f n (!s)) ∨
        (6*(frame s (registers n)).1 ≤ (frame s (registers n)).2.1 ∧ 1/2 ≤ displacement f n s)):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply test_at_switches
  intro n late s five turn
  by_contra small
  have ratio:=five_ratio (by omega : 5≤n) s five
  obtain ⟨one,two,three⟩:=paired_small hf ratio small
  rcases check n late s ratio turn with h|h|⟨six,h⟩
  · exact (not_lt_of_ge h) one
  · exact (not_lt_of_ge h) two
  · exact (not_lt_of_ge h) (three six)

#print axioms paired_small
#print axioms rational_endpoint_test
end MinkowskiSeparation.Bisection.Fourfold

