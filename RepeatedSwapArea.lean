import UniformSwapGap
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

def squareW (w:Word):Word:=w.merge w
def cubeW (w:Word):Word:=w.merge (squareW w)
def trN (w:Word):ℕ:=w.a+w.d
def areaN (w:Word):ℕ:=w.b*w.c

theorem trace_three {w:Word} (low:Floor 1 w) (det:determinant w=1):3≤trN w:=by
  obtain ⟨a,b,c,d⟩:=low
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:w.a*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  by_contra! small
  change w.a+w.d<3 at small
  rw [show w.a=1 by omega,show w.d=1 by omega,one_mul] at eq
  have pos:=Nat.mul_pos b c
  omega

theorem square_area (w:Word):areaN (squareW w)=areaN w*(trN w)^2:=by
  unfold areaN squareW trN Word.merge;ring

theorem lower_area {w:Word} (low:Floor 1 w) (det:determinant w=1):
    trN w ≤ areaN w+2:=by
  obtain ⟨a,b,c,d⟩:=low
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  obtain ⟨x,ax⟩:=Nat.exists_eq_add_of_le a
  obtain ⟨y,dy⟩:=Nat.exists_eq_add_of_le d
  unfold trN areaN
  have eq:w.a*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  rw [ax,dy] at eq ⊢
  nlinarith only [eq,Nat.zero_le (x*y)]

theorem square_room {w:Word} (low:Floor 1 w) (det:determinant w=1) (tr:7≤trN w):
    9≤areaN (squareW w) ∧ 5*(trN w)^2 ≤ areaN (squareW w):=by
  have v:=lower_area low det
  have five:5 ≤ areaN w:=by omega
  have sq:49 ≤ (trN w)^2:=Nat.pow_le_pow_left tr 2
  rw [square_area]
  have le:=Nat.mul_le_mul_right ((trN w)^2) five
  exact ⟨by omega,le⟩

theorem cube_room {w:Word} (low:Floor 1 w) (det:determinant w=1):
    9≤areaN (cubeW w) ∧ 5*(trN w)^2 ≤ areaN (cubeW w):=by
  have three:=trace_three low det
  have bc:1≤areaN w:=Nat.mul_pos low.2.1 low.2.2.1
  let k:=w.a^2+w.a*w.d+w.d^2+w.b*w.c
  have fact:areaN (cubeW w)=areaN w*k^2:=by dsimp [cubeW,squareW,areaN,k,Word.merge];ring
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:w.a*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  have traceEq:(trN w)^2=k+1:=by dsimp [trN,k];nlinarith only [eq]
  have nine:9≤(trN w)^2:=Nat.pow_le_pow_left three 2
  have eight:8≤k:=by omega
  have sz:5*(k+1) ≤ k^2:=by nlinarith only [Nat.mul_le_mul_right k eight,eight]
  have coeff:=Nat.mul_le_mul_right (k^2) bc
  rw [fact,traceEq];simp only [one_mul] at coeff
  exact ⟨by omega,by omega⟩

theorem scaled_apply (w:Word) (s:ℝ≥0) (e:V):
    applyWord w (scaled s e)=scaled s (applyWord w e):=by
  apply Prod.ext <;> dsimp [applyWord,scaled] <;> ring

theorem repeated_eigen {w:Word} {e:V} {lam:ℝ≥0} (eig:applyWord w e=scaled lam e):
    applyWord (squareW w) e=scaled (lam^2) e ∧ applyWord (cubeW w) e=scaled (lam^3) e:=by
  have sq:applyWord (squareW w) e=scaled (lam^2) e:=by
    rw [squareW,apply_merge,eig,scaled_apply,eig];apply Prod.ext <;> dsimp [scaled] <;> ring
  refine ⟨sq,?_⟩
  rw [cubeW,apply_merge,sq,scaled_apply,eig]
  apply Prod.ext <;> dsimp [scaled] <;> ring

#print axioms square_room
#print axioms cube_room
#print axioms repeated_eigen
end
end MinkowskiSeparation.Swaps.Distortion

