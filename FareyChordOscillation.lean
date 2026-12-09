import Mathlib
namespace MinkowskiSeparation.ChordOscillation

structure Form where
  a:ℕ
  b:ℕ
  c:ℕ
def Form.value (q:Form) (u v:ℝ):ℝ:=q.a*u^2+q.b*u*v+q.c*v^2
def Form.twice (q:Form):Form:=⟨2*q.a,2*q.b,2*q.c⟩
def Form.below (x y:Form):Bool:=decide (100*x.a≤27*y.a ∧ 100*x.b≤27*y.b ∧ 100*x.c≤27*y.c)

structure Cell where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
def Cell.x (w:Cell) (u v:ℝ):ℝ:=w.a*u+w.b*v
def Cell.y (w:Cell) (u v:ℝ):ℝ:=w.c*u+w.d*v
def Cell.mass (w:Cell):Form:=⟨w.a*w.c,w.a*w.d+w.b*w.c,w.b*w.d⟩
def Cell.left (w:Cell):Cell:=⟨w.a,w.b,w.a+w.c,w.b+w.d⟩
def Cell.right (w:Cell):Cell:=⟨w.a+w.c,w.b+w.d,w.c,w.d⟩
def Cell.splitA (w:Cell):Cell:=⟨w.a,w.a+w.b,w.c,w.c+w.d⟩
def Cell.splitB (w:Cell):Cell:=⟨w.a+w.b,w.b,w.c+w.d,w.d⟩
def separated (q:Form) (hist:List Form):Bool:=
  hist.any fun r=>q.below r || r.below q
def clear (w:Cell) (hist:List Form):ℕ→Bool
  | 0=>separated w.mass hist
  | k+1=>separated w.mass hist ||
      (let next:=(w.mass::hist).map Form.twice;clear w.left next k && clear w.right next k)
termination_by structural k=>k
def cones (w:Cell) (h:ℕ):ℕ→Bool
  | 0=>clear w [] h
  | d+1=>cones w.splitA h d && cones w.splitB h d

def Band (e z:ℝ):Prop:=27*e<100*z ∧ z≤e
def Survives (a b e:ℝ):ℕ→Prop
  | 0=>Band e (a*b)
  | k+1=>Band e (a*b) ∧ (Survives a (a+b) (2*e) k ∨ Survives (a+b) b (2*e) k)
termination_by structural k=>k

theorem mass_value (w:Cell) (u v:ℝ):(w.mass.value u v)=w.x u v*w.y u v:=by
  simp only [Cell.mass,Form.value,Cell.x,Cell.y,Nat.cast_add,Nat.cast_mul];ring
theorem twice_value (r:Form) (u v:ℝ):r.twice.value u v=2*r.value u v:=by
  simp only [Form.twice,Form.value,Nat.cast_mul,Nat.cast_ofNat];ring
theorem below_bound {x y:Form} (H:x.below y=true) {u v:ℝ} (U:0≤u) (V:0≤v):
    100*x.value u v≤27*y.value u v:=by
  obtain ⟨A,B,C⟩:=of_decide_eq_true H
  have A':100*(x.a:ℝ)≤27*y.a:=by exact_mod_cast A
  have B':100*(x.b:ℝ)≤27*y.b:=by exact_mod_cast B
  have C':100*(x.c:ℝ)≤27*y.c:=by exact_mod_cast C
  unfold Form.value
  nlinarith only [mul_le_mul_of_nonneg_right A' (sq_nonneg u),mul_le_mul_of_nonneg_right B' (mul_nonneg U V),
    mul_le_mul_of_nonneg_right C' (sq_nonneg v)]

theorem incompatible {x y:Form} {u v e:ℝ} (U:0≤u) (V:0≤v) (H:x.below y=true)
    (X:Band e (x.value u v)) (Y:Band e (y.value u v)):False:=by
  linarith only [below_bound H U V,X.1,Y.2]

theorem checked_node {u v e:ℝ} (U:0≤u) (V:0≤v) (w:Cell) (hist:List Form)
    (K:∀r∈hist,Band e (r.value u v)) (M:Band e (w.mass.value u v))
    (H:separated w.mass hist=true):False:=by
  obtain ⟨r,mem,comp⟩:=List.any_eq_true.mp H
  rcases Bool.or_eq_true_iff.mp comp with a|b
  · exact incompatible U V a M (K r mem)
  · exact incompatible U V b (K r mem) M

theorem clear_sound {u v:ℝ} (U:0≤u) (V:0≤v) (h:ℕ) (w:Cell) (hist:List Form) (e:ℝ)
    (K:∀r∈hist,Band e (r.value u v)) (ok:clear w hist h=true):
    ¬Survives (w.x u v) (w.y u v) e h:=by
  intro alive
  induction h generalizing w hist e with
  | zero=>
    rw [clear] at ok
    rw [Survives] at alive
    exact checked_node U V w hist K ((mass_value w u v).symm ▸ alive) ok
  | succ k ih=>
    rw [Survives] at alive
    have M:Band e (w.mass.value u v):=(mass_value w u v).symm ▸ alive.1
    rw [clear] at ok
    rcases Bool.or_eq_true_iff.mp ok with S|N
    · exact checked_node U V w hist K M S
    obtain ⟨L,R⟩:=Bool.and_eq_true_iff.mp N
    have T:∀r∈(w.mass::hist).map Form.twice,Band (2*e) (r.value u v):=by
      intro r hr
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr
      have Y:Band e (y.value u v):=(List.mem_cons.mp hy).elim (fun H=>H ▸ M) (K y)
      rw [twice_value]
      exact ⟨by linarith only [Y.1],by linarith only [Y.2]⟩
    rcases alive.2 with A|B
    · apply ih w.left _ (2*e) T L
      convert A using 1 <;> simp [Cell.left,Cell.x,Cell.y] <;> ring
    · apply ih w.right _ (2*e) T R
      convert B using 1 <;> simp [Cell.right,Cell.x,Cell.y] <;> ring

theorem cones_sound (d h:ℕ) (w:Cell) {e u v:ℝ} (U:0≤u) (V:0≤v) (ok:cones w h d=true):
    ¬Survives (w.x u v) (w.y u v) e h:=by
  induction d generalizing w u v with
  | zero=>exact clear_sound U V h w [] e (by simp) ok
  | succ d ih=>
    rw [cones] at ok
    obtain ⟨A,B⟩:=Bool.and_eq_true_iff.mp ok
    by_cases H:v≤u
    · have P:=ih w.splitA (sub_nonneg.mpr H) V A
      convert P using 2 <;> simp [Cell.splitA,Cell.x,Cell.y] <;> ring
    · have P:=ih w.splitB U (sub_nonneg.mpr (le_of_not_ge H)) B
      convert P using 2 <;> simp [Cell.splitB,Cell.x,Cell.y] <;> ring
#print axioms clear_sound
#print axioms cones_sound
end MinkowskiSeparation.ChordOscillation
