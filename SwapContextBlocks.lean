import PositiveSwapEigenray
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

theorem enlarge {h g:ℝ≥0} {e u:V} (le_:h ≤ g) (co:cone h e u):cone g e u:=by
  obtain ⟨s,hs,lo,hi⟩:=co
  refine ⟨s,hs,lo,hi.trans ?_⟩
  constructor <;> dsimp [scaled] <;> gcongr

def wordRay (w:Word) (z:ℝ≥0):ℝ≥0:=ray w.a w.b w.c w.d z
def distortion (k:ℕ):ℝ≥0:=1+1/4^k

theorem word_cone {w:Word} {k:ℕ} (low:Floor (2^k) w) (det:determinant w=1) (z v:ℝ≥0):
    cone (distortion k) (1,wordRay w v) (1,wordRay w z):=by
  obtain ⟨a,b,c,d⟩:=low
  have t:0<2^k:=Nat.two_pow_pos _
  have A:0<(w.a:ℝ≥0):=by exact_mod_cast t.trans_le a
  have B:0<(w.b:ℝ≥0):=by exact_mod_cast t.trans_le b
  have C:0<(w.c:ℝ≥0):=by exact_mod_cast t.trans_le c
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:(w.a:ℕ)*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  apply enlarge _ (diameter_ray A B C (by exact_mod_cast eq) z v)
  unfold distortion
  gcongr 1
  apply one_div_le_one_div_of_le (by positivity)
  have bc:=Nat.mul_le_mul b c
  rw [←Nat.mul_pow,show 2*2=4 by decide] at bc
  exact_mod_cast bc

theorem block_cone {w:List Bool} {ws:List (List Bool)} (first:Floor 1 (matrixWord w))
    (blocks:∀ v∈ws,Floor 1 (matrixWord v)) (z v:ℝ≥0):
    let ctx:=matrixWord (w++ws.flatten)
    cone (distortion ws.length) (1,wordRay ctx v) (1,wordRay ctx z):=
  word_cone (block_floor first blocks) (determinant_one _) z v

theorem reversed_row (w:List Bool) (u:V):
    rowWord u.swap (matrixWord w.reverse)=(applyWord (matrixWord w) u).swap:=by
  obtain ⟨a,b,c,d⟩:=reversed_matrix w
  apply Prod.ext <;> dsimp [rowWord,applyWord] <;> simp only [a,b,c,d] <;> ring

theorem pal_diagonal {v:List Bool} (pal:v.reverse=v):(matrixWord v).a=(matrixWord v).d:=by
  simpa only [pal] using (reversed_matrix v).1

#print axioms word_cone
#print axioms block_cone
#print axioms reversed_row
end
end MinkowskiSeparation.Swaps.Distortion

