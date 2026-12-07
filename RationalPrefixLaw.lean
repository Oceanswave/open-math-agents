import FiniteIntegerSeparation
namespace MinkowskiSeparation.Strong
open MinkowskiLocalSlopes.Mesh.Orbit

def Evaluates (s:Box) (n:ℕ) : Prop := ∀ u v : ℕ,0<u → 0<v →
    let z:=question v (u+v)
    question (s.a*u+s.c*v) (s.b*u+s.d*v) = (s.j*2^z.2+z.1,n+z.2)

theorem root_evaluates : Evaluates root 0 := by
  intro u v _ _
  simp [root]

private theorem before_left {u v:ℕ} (hu:0<u) (hv:0<v) :
    question v ((u+v)+v)=((question v (u+v)).1,(question v (u+v)).2+1) := by
  conv_lhs=>rw [question]
  simp only [if_neg (by omega : v≠0),if_neg (by omega : ¬(u+v+v≤v)),
    if_pos (by omega : 2*v≤u+v+v),show u+v+v-v=u+v by omega]

private theorem before_right {u v:ℕ} (hu:0<u) (hv:0<v) :
    question (u+v) (u+(u+v))=(2^(question v (u+v)).2+(question v (u+v)).1,(question v (u+v)).2+1) := by
  conv_lhs=>rw [question]
  simp only [if_neg (by omega : u+v≠0),if_neg (by omega : ¬(u+(u+v)≤u+v)),
    if_neg (by omega : ¬(2*(u+v)≤u+(u+v))),show 2*(u+v)-(u+(u+v))=v by omega]

theorem evaluates_left {s n} (h:Evaluates s n) : Evaluates s.left (n+1) := by
  intro u v hu hv
  have step:=h (u+v) v (by omega) hv
  dsimp only at step ⊢
  rw [before_left hu hv] at step
  simp only [Box.left]
  rw [show s.a*u+(s.a+s.c)*v=s.a*(u+v)+s.c*v by ring,
    show s.b*u+(s.b+s.d)*v=s.b*(u+v)+s.d*v by ring,step]
  simp only [pow_succ]
  congr 1 <;> ring

theorem evaluates_right {s n} (h:Evaluates s n) : Evaluates s.right (n+1) := by
  intro u v hu hv
  have step:=h u (u+v) hu (by omega)
  dsimp only at step ⊢
  rw [before_right hu hv] at step
  simp only [Box.right]
  rw [show (s.a+s.c)*u+s.c*v=s.a*u+s.c*(u+v) by ring,
    show (s.b+s.d)*u+s.d*v=s.b*u+s.d*(u+v) by ring,step]
  simp only [pow_succ]
  congr 1 <;> ring

def path (s:Box) : ℕ→ℕ→Box
  | 0,_=>s
  | n+1,k=>if k%2=0 then path s.left n (k/2) else path s.right n (k/2)

theorem evaluate_path {s m} (h:Evaluates s m) (n k:ℕ) : Evaluates (path s n k) (m+n) := by
  induction n generalizing s m k with
  | zero=>simpa [path] using h
  | succ n ih=>
    rw [path]
    split
    · simpa only [show m+(n+1)=m+1+n by omega] using ih (evaluates_left h) (k/2)
    · simpa only [show m+(n+1)=m+1+n by omega] using ih (evaluates_right h) (k/2)
end MinkowskiSeparation.Strong

