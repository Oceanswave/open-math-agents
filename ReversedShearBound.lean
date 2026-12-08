import ReversedEndpointBalance
import RunWordMesh
open private MinkowskiSeparation.RunGrowth.zeros MinkowskiSeparation.RunGrowth.ones from RunWordMesh
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem shear_choice {k x y:ℝ} :
    k*x*y ≤ x^2-y^2 ∨ k*x*(k*x+y) ≤ (k*x+y)^2-x^2 := by
  by_cases h:k*x*y ≤ x^2-y^2
  · exact Or.inl h
  · right;linarith only [h]

theorem shear_shape {k x y:ℝ} (kp:0≤k) (xp:0<x) (yp:0<y)
    (gap:k*x*y≤x^2-y^2) : x*y ≤ (1/Real.sqrt (k^2+4))*(x^2+y^2) := by
  have rad:0 < k^2+4:=by positivity
  have rt:=Real.sq_sqrt rad.le
  have pp:0<Real.sqrt (k^2+4):=Real.sqrt_pos.mpr rad
  have A:0≤k*x*y:=by positivity
  have G:=pow_le_pow_left₀ A gap 2
  have sq:(x*y*Real.sqrt (k^2+4))^2 ≤ (x^2+y^2)^2:=by
    rw [mul_pow,rt]
    nlinarith only [G]
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ pp).mpr
  by_contra! bad
  nlinarith only [sq,mul_pos (sub_pos.mpr bad) (show 0<x*y*Real.sqrt (k^2+4)+(x^2+y^2) by positivity)]

def endpointHit (f:ℝ→ℝ) (k n i:ℕ):Prop :=
  ∃ j∈({i,i+1}:Finset ℕ),(vertex n j).2^2*|f (point n j)-point n j| < 1/Real.sqrt ((k:ℝ)^2+4)

theorem shape_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k n i:ℕ} (rev:reversedEdge n i)
    (shape:((mesh n i).b:ℝ)*(mesh n i).d ≤ 1/Real.sqrt ((k:ℝ)^2+4)*
      (((mesh n i).b:ℝ)^2+(mesh n i).d^2)) : endpointHit f k n i := by
  let L:=|f (point n i)-point n i|
  let R:=|f (point n (i+1))-point n (i+1)|
  have sum:=reverse_error_sum hf rev
  have bp:0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have dp:0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  have room:L+R<1/(((mesh n i).b:ℝ)*(mesh n i).d):=by
    change _+_ < 1/((vertex n i).2*(vertex n (i+1)).2:ℝ)
    dsimp [L,R]
    linarith only [sum,show 0<1/(2:ℝ)^n by positivity]
  rcases balanced_endpoint_bound bp dp room shape with a|b
  · exact ⟨i,by simp,a⟩
  · exact ⟨i+1,by simp,b⟩

theorem repeated_children_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k n i j:ℕ}
    (start:reversedEdge n i) (finish:reversedEdge (n+k) j)
    (same:j=i*2^k ∨ j=i*2^k+(2^k-1)) :
    endpointHit f k n i ∨ endpointHit f k (n+k) j := by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have kp:0≤(k:ℝ):=by positivity
  rcases same with left|right
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.zeros n i k
    rcases shear_choice (k:=(k:ℝ)) (x:=b) (y:=d) with g|g
    · exact Or.inl (shape_hit hf start (shear_shape kp bp dp g))
    · right;apply shape_hit hf finish
      rw [B,D];push_cast
      have v:=shear_shape kp (show 0<(k:ℝ)*b+d by positivity) bp (by simpa only [mul_comm b ((k:ℝ)*b+d),mul_right_comm] using g)
      change b*(↑k*b+d)≤_*(b^2+(↑k*b+d)^2)
      simpa only [mul_comm ((k:ℝ)*b+d) b,add_comm (((k:ℝ)*b+d)^2) (b^2)] using v
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.ones n i k
    rcases shear_choice (k:=(k:ℝ)) (x:=d) (y:=b) with g|g
    · left;apply shape_hit hf start
      simpa only [mul_comm d b,add_comm (d^2) (b^2)] using shear_shape kp dp bp g
    · right;apply shape_hit hf finish
      rw [B,D];push_cast
      exact shear_shape kp (show 0<(k:ℝ)*d+b by positivity) dp (by linarith only [g])

#print axioms shear_choice
#print axioms shear_shape
#print axioms repeated_children_hit
end MinkowskiSeparation.MixedGrowth.Chords

