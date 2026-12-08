import MatchedSwapCones
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump
open scoped NNReal
noncomputable section

def A:=lbit.merge rbit
def B:=rbit.merge lbit
def sandwich (s v:Word):Word:=(s.merge v).merge s
def top (v s t:Word) (u l:V):ℝ≥0:=score (v.merge t) (sandwich s v) u l
def bottom (v t:Word) (u l:V):ℝ≥0:=score Jump.unit (sandwich t v) u l

theorem mirror (v:Word) (diag:v.a=v.d) (e:V):
    pair e.swap (applyWord (sandwich A v) e)=pair e.swap (applyWord (sandwich B v) e):=by
  dsimp [pair,applyWord,sandwich,Word.merge,A,B,lbit,rbit]
  push_cast
  rw [diag];ring

theorem ideal {v s t:Word} (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    {e:V} {lam:ℝ≥0} (eigen:applyWord (v.merge t) e=scaled lam e):
    top v s t e e.swap=lam^2*bottom v t e e.swap:=by
  have mir:pair e.swap (applyWord (sandwich s v) e)=pair e.swap (applyWord (sandwich t v) e):=by
    rcases op with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mirror v pal e
    · exact (mirror v pal e).symm
  unfold top bottom score
  rw [mir,eigen]
  dsimp [Q,scaled,applyWord,Jump.unit]
  push_cast
  ring

theorem palindromic_bounds {v s t:Word} (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    {e u l:V} {lam h g:ℝ≥0} (eigen:applyWord (v.merge t) e=scaled lam e)
    (pos:0 < bottom v t e e.swap) (hu:cone h e u) (hl:cone g e.swap l):
    top v s t u l ≤ (h^3*g*lam^2)*bottom v t u l ∧
    lam^2*bottom v t u l ≤ (h^3*g)*top v s t u l:=by
  have one:=compare hu hl (v.merge t) (sandwich s v) Jump.unit (sandwich t v)
  have two:=compare hu hl Jump.unit (sandwich t v) (v.merge t) (sandwich s v)
  change top v s t u l*bottom v t e e.swap ≤ h^3*g*(top v s t e e.swap*bottom v t u l) at one
  change bottom v t u l*top v s t e e.swap ≤ h^3*g*(bottom v t e e.swap*top v s t u l) at two
  rw [ideal pal op eigen] at one two
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    calc top v s t u l*bottom v t e e.swap ≤ _:=one
         _=(h^3*g*lam^2*bottom v t u l)*bottom v t e e.swap:=by ring
  · apply (mul_le_mul_iff_left₀ pos).mp
    calc lam^2*bottom v t u l*bottom v t e e.swap=bottom v t u l*(lam^2*bottom v t e e.swap):=by ring
         _ ≤ _:=two
         _=h^3*g*top v s t u l*bottom v t e e.swap:=by ring

theorem strict_tests {n d h v b:ℝ≥0} (dp:0<d) (max_:n ≤ h*v*d) (min_:v*d ≤ h*n):
    (h*v < b → n < b*d) ∧ (h*b < v → b*d < n):=by
  constructor
  · intro lt;exact max_.trans_lt (mul_lt_mul_of_pos_right lt dp)
  · intro lt;by_contra! bad
    have z:=mul_le_mul_of_nonneg_left bad (zero_le : 0 ≤ h)
    have fail:h*(b*d) < v*d:=by rw [←mul_assoc];exact mul_lt_mul_of_pos_right lt dp
    exact (not_lt_of_ge (min_.trans z)) fail

#print axioms ideal
#print axioms palindromic_bounds
#print axioms strict_tests
end
end MinkowskiSeparation.Swaps.Distortion

