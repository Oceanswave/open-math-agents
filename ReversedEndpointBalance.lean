import ReversalHeightBudget
import PrimitiveRecursion
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem reverse_error_sum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    |f (point n i)-point n i| + |f (point n (i+1))-point n (i+1)| + 1/(2:ℝ)^n =
    1/((vertex n i).2*(vertex n (i+1)).2:ℝ) := by
  obtain ⟨_,_,pos,neg⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  rw [abs_of_pos (sub_pos.mpr pos),abs_of_neg (sub_neg.mpr neg),←width n i rev.1,
    (mesh_value hf rev.1.le).2,(mesh_value hf rev.1).2]
  push_cast
  ring

theorem balanced_endpoint_bound {b d L R c:ℝ} (bp:0<b) (dp:0<d)
    (room:L+R < 1/(b*d)) (shape:b*d ≤ c*(b^2+d^2)) :
    b^2*L < c ∨ d^2*R < c := by
  by_contra! h
  have w: (L+R)*(b*d)<1:=(lt_div_iff₀ (mul_pos bp dp)).mp room
  have gap:=mul_lt_mul_of_pos_right w (mul_pos bp dp)
  have A:=mul_le_mul_of_nonneg_right h.1 (sq_nonneg d)
  have B:=mul_le_mul_of_nonneg_right h.2 (sq_nonneg b)
  nlinarith only [gap,shape,A,B]

theorem ratio_bound {a b k t:ℝ} (ap:0≤a) (kp:0<k) (tk:k≤t) (ratio:t*a≤k*b) :
    (t^2+k^2)*a*b ≤ (k*t)*(a^2+b^2) := by
  have diff:0≤t*b-k*a:=by
    have ab:a≤b:=(le_of_mul_le_mul_left (by nlinarith only [ratio,mul_le_mul_of_nonneg_right tk ap] : k*a≤k*b) kp)
    nlinarith only [mul_le_mul_of_nonneg_right tk (ap.trans ab),mul_le_mul_of_nonneg_left ab kp.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ratio) diff]

theorem ratio_small_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {k t:ℕ} (kp:0<k) (ord:k≤t)
    (ratio:t*min (vertex n i).2 (vertex n (i+1)).2 ≤ k*max (vertex n i).2 (vertex n (i+1)).2) :
    ∃ j∈({i,i+1}:Finset ℕ),((t:ℝ)^2+k^2)*(vertex n j).2^2*|f (point n j)-point n j| < (k:ℝ)*t := by
  let b:ℝ:=(vertex n i).2
  let d:ℝ:=(vertex n (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have tr:(k:ℝ)≤t:=by exact_mod_cast ord
  have R:(t:ℝ)*min b d ≤ k*max b d:=by dsimp[b,d];exact_mod_cast ratio
  have shape:((t:ℝ)^2+k^2)*b*d ≤ (k:ℝ)*t*(b^2+d^2):=by
    rcases le_total b d with a|a
    · rw [min_eq_left a,max_eq_right a] at R
      exact ratio_bound bp.le kr tr R
    · rw [min_eq_right a,max_eq_left a] at R
      simpa only [mul_right_comm ((t:ℝ)^2+k^2) d b,add_comm (d^2) (b^2)] using ratio_bound dp.le kr tr R
  have denpos:0<(t:ℝ)^2+k^2:=by positivity
  have bound:b*d ≤ ((k:ℝ)*t/((t:ℝ)^2+k^2))*(b^2+d^2):=by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ denpos).mpr (by linarith only [shape])
  have room:=reverse_error_sum hf rev
  change _ = 1/(b*d) at room
  rcases balanced_endpoint_bound (L:=|f (point n i)-point n i|) (R:=|f (point n (i+1))-point n (i+1)|) bp dp (by linarith only [room,show 0<1/(2:ℝ)^n by positivity]) bound with l|r
  · exact ⟨i,by simp,by change _*b^2*_ < _;linarith only [(lt_div_iff₀ denpos).mp l]⟩
  · exact ⟨i+1,by simp,by change _*d^2*_ < _;linarith only [(lt_div_iff₀ denpos).mp r]⟩

#print axioms reverse_error_sum
#print axioms balanced_endpoint_bound
#print axioms ratio_small_endpoint
end MinkowskiSeparation.MixedGrowth.Chords

