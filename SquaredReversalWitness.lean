import ReversedBirthPrecision
open private MinkowskiSeparation.RunGrowth.zeros MinkowskiSeparation.RunGrowth.ones from RunWordMesh
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def squaredHit (n i:ℕ):Prop :=
  ∃ j∈({i,i+1}:Finset ℕ),29*((vertex n j).2*|intGap n j|:ℤ)^2<((2:ℤ)^n)^2

theorem integer_shape {x y:ℤ} (xp:0 < x) (yp:0 < y) (gap:5*x*y≤x^2-y^2):
    29*(x*y)^2 ≤ (x^2+y^2)^2 := by
  have G:=pow_le_pow_left₀ (show 0≤5*x*y by positivity) gap 2
  nlinarith only [G]

theorem integer_balance {b d L R M:ℤ} (bp:0 < b) (dp:0 < d) (lp:0≤L) (rp:0≤R)
    (budget:d*L+b*R+b*d=M) (shape:29*(b*d)^2 ≤ (b^2+d^2)^2):
    29*(b*L)^2 < M^2 ∨ 29*(d*R)^2 < M^2 := by
  let C:=min (b*L) (d*R)
  have cp:0≤C:=le_min (mul_nonneg bp.le lp) (mul_nonneg dp.le rp)
  have l:=mul_le_mul_of_nonneg_right (min_le_left (b*L) (d*R)) (sq_nonneg d)
  have r:=mul_le_mul_of_nonneg_right (min_le_right (b*L) (d*R)) (sq_nonneg b)
  have room:C*(b^2+d^2)<M*(b*d):=by
    unfold C
    nlinarith only [l,r,congrArg (·*(b*d)) budget,sq_pos_of_pos (mul_pos bp dp)]
  have A:C^2*(b^2+d^2)^2 < M^2*(b*d)^2:=by
    have pos:0 < M*(b*d)+C*(b^2+d^2):=by
      have g:0≤C*(b^2+d^2):=by positivity
      linarith only [room,g]
    nlinarith only [mul_pos (sub_pos.mpr room) pos]
  have B:=mul_le_mul_of_nonneg_left shape (sq_nonneg C)
  have small:29*C^2 < M^2:=by
    apply lt_of_mul_lt_mul_right (a:=(b*d)^2) _ (sq_nonneg _)
    nlinarith only [A,B]
  rcases le_total (b*L) (d*R) with h|h
  · left;simpa only [C,min_eq_left h] using small
  · right;simpa only [C,min_eq_right h] using small

theorem squared_of_shape {n i:ℕ} (rev:reversedEdge n i)
    (shape:let b:ℤ:=(mesh n i).b;let d:ℤ:=(mesh n i).d;29*(b*d)^2≤(b^2+d^2)^2):squaredHit n i := by
  have bp:0<((vertex n i).2:ℤ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℤ):=by exact_mod_cast positive n (i+1)
  rcases integer_balance bp dp (abs_nonneg _) (abs_nonneg _) (gap_budget rev) shape with l|r
  · exact ⟨i,by simp,l⟩
  · exact ⟨i+1,by simp,r⟩

theorem squared_five {n i j:ℕ} (start:reversedEdge n i) (finish:reversedEdge (n+5) j)
    (same:j=i*32 ∨ j=i*32+31):squaredHit n i ∨ squaredHit (n+5) j := by
  let b:ℤ:=(mesh n i).b
  let d:ℤ:=(mesh n i).d
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  rcases same with h|h
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.zeros n i 5
    norm_num at B D
    by_cases shape:5*b*d≤b^2-d^2
    · exact Or.inl (squared_of_shape start (integer_shape bp dp shape))
    · right;apply squared_of_shape finish;dsimp only
      rw [B,D];push_cast
      have DP:0<5*b+d:=by positivity
      have g:5*(5*b+d)*b≤(5*b+d)^2-b^2:=by linarith only [shape]
      change 29*(b*(5*b+d))^2≤(b^2+(5*b+d)^2)^2
      simpa only [mul_comm (5*b+d) b,add_comm ((5*b+d)^2) (b^2)] using integer_shape DP bp g
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.ones n i 5
    norm_num at B D
    by_cases shape:5*d*b≤d^2-b^2
    · left;apply squared_of_shape start
      simpa only [mul_comm d b,add_comm (d^2) (b^2)] using integer_shape dp bp shape
    · right;apply squared_of_shape finish;dsimp only
      rw [B,D];push_cast
      exact integer_shape (show 0<5*d+b by positivity) dp (by linarith only [shape])

#print axioms integer_shape
#print axioms integer_balance
#print axioms squared_five
end MinkowskiSeparation.MixedGrowth.Chords

