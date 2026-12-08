import SwapConePositivity
import ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open MinkowskiSeparation.Swaps MinkowskiSeparation.Jump

structure Quadratic where
  A : ℤ
  B : ℤ
  C : ℤ
deriving DecidableEq, Repr

noncomputable def Quadratic.eval (q:Quadratic) (u v:ℝ):ℝ:=form q.A q.B q.C u v
def Quadratic.positive (q:Quadratic):Bool:=strictCone q.A q.B q.C
def Quadratic.neg (q:Quadratic):Quadratic:=⟨-q.A,-q.B,-q.C⟩

def baseForm (b d M:ℤ) : Quadratic :=
  ⟨(2*b+d)*(b+d)-4*M,(2*b+d)*(b+2*d)+(b+d)^2-12*M,(b+d)*(b+2*d)-4*M⟩

def Quadratic.restrict (q:Quadratic) (a b c d:ℤ) : Quadratic :=
  ⟨q.A*a^2+q.B*a*b+q.C*b^2,2*q.A*a*c+q.B*(a*d+b*c)+2*q.C*b*d,
    q.A*c^2+q.B*c*d+q.C*d^2⟩

theorem eval_restrict (q:Quadratic) (a b c d:ℤ) (u v:ℝ) :
    (q.restrict a b c d).eval u v=q.eval (a*u+c*v) (b*u+d*v) := by
  unfold Quadratic.eval Quadratic.restrict form;push_cast;ring

theorem eval_neg (q:Quadratic) (u v:ℝ) : q.neg.eval u v= -q.eval u v := by
  unfold Quadratic.neg Quadratic.eval form;push_cast;ring

noncomputable def swapDifference (s:Box) (u v:ℝ):ℝ :=
  mass s.b s.d (2*u+v) (u+v)*mass s.b s.d (u+v) (u+2*v)-4*s.m*energy u v

theorem eval_base (s:Box) (u v:ℝ) :
    (baseForm s.b s.d s.m).eval u v=swapDifference s u v := by
  unfold baseForm Quadratic.eval swapDifference mass energy form;push_cast;ring

theorem value_at_unit (s:Box) (z:ℝ) :
    swapDifference s 1 z=pairMass s z-4*s.m*energy 1 z := by
  unfold swapDifference pairMass leftMass rightMass mass;ring

def forbidden01 (s:Box) (w:Word) : Bool :=
  ((baseForm s.b s.d s.m).restrict w.a w.b w.c w.d).positive
def forbidden10 (s:Box) (w:Word) : Bool :=
  ((baseForm s.b s.d s.m).restrict w.a w.b w.c w.d).neg.positive

theorem finite_swap_test (s:Box) (w:Word) :
    (forbidden01 s w=true ↔ ∀ u v:ℝ,0 < u → 0 < v →
      0 < swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)) ∧
    (forbidden10 s w=true ↔ ∀ u v:ℝ,0 < u → 0 < v →
      swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v) < 0) := by
  let q:=(baseForm s.b s.d s.m).restrict w.a w.b w.c w.d
  have H (p:Quadratic) : p.positive=true ↔ ∀ u v:ℝ,0< u → 0< v → 0< p.eval u v:=strictCone_iff ..
  have val (u v:ℝ):q.eval u v=swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v):=by
    dsimp only [q];rw [eval_restrict,eval_base];push_cast;rfl
  change (q.positive=true ↔ _) ∧ (q.neg.positive=true ↔ _)
  rw [H,H]
  simp [eval_neg,val]

theorem exists_allowed (s:Box) (w:Word) :
    (forbidden01 s w=false ↔ ∃ u v:ℝ,0 < u ∧ 0 < v ∧
      swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)≤0) ∧
    (forbidden10 s w=false ↔ ∃ u v:ℝ,0 < u ∧ 0 < v ∧
      0≤ swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)) := by
  obtain ⟨a,b⟩:=finite_swap_test s w
  simp only [Bool.eq_false_iff,ne_eq] 
  rw [a,b]
  push_neg
  tauto

#print axioms eval_restrict
#print axioms eval_base
#print axioms finite_swap_test
#print axioms exists_allowed
end MinkowskiSeparation.MixedGrowth.Chords.Swap

