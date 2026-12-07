import ParallelLineCapacity
import CenteredWordBounds
namespace MinkowskiProjective.Shifted
open MinkowskiSeparation MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiProjective.Bounds MinkowskiProjective.Bounds.Eight
def Traces (s:Box) (h x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ s.c ∧
  (s.j:ℝ) ≤ s.m*(x+h) ∧ (s.m:ℝ)*(x+h) ≤ s.j+1
private theorem left_up {s:Box} {x h:ℝ} (hit:Traces s.left h x) : Traces s h x:=by
  obtain ⟨a,c,l,r⟩:=hit
  simp only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a c l r
  exact ⟨a,by nlinarith only [a,c],by nlinarith only [l],by nlinarith only [r]⟩
private theorem right_up {s:Box} {x h:ℝ} (hit:Traces s.right h x) : Traces s h x:=by
  obtain ⟨a,c,l,r⟩:=hit
  simp only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r
  exact ⟨by nlinarith only [a,c],c,by nlinarith only [l],by nlinarith only [r]⟩
theorem ancestor {k i t:ℕ} {x h:ℝ} (hit:Traces (mesh (k+t) i) h x) :
    Traces (mesh k (i/2^t)) h x:=by
  induction t generalizing i with
  | zero=>simpa using hit
  | succ t ih=>
    have prior:Traces (mesh (k+t) (i/2)) h x:=by
      by_cases ev:i%2=0
      · have e:i=2*(i/2):=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
        exact left_up (a ▸ hit)
      · have e:i=2*(i/2)+1:=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
        exact right_up (a ▸ hit)
    simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm 2 (2^t)] using ih prior

noncomputable def coeff (s:Box) (h:ℝ):Four ℝ:=
  ⟨s.m*((s.a:ℝ)+h*s.b)-s.j*s.b,s.m*((s.c:ℝ)+h*s.d)-s.j*s.d,s.b,s.d⟩
private theorem eval_form (s:Box) (h:ℝ) (N j u v:ℕ) :
    form (coeff s h) N j v (u+v) =
      ((s.m:ℝ)*N)*(((s.a:ℝ)*u+s.c*v)+h*(s.b*u+(s.d:ℝ)*v))-
        ((s.j:ℝ)*N+j)*(s.b*u+(s.d:ℝ)*v):=by
  unfold form coeff
  push_cast
  ring

private theorem signs {s:Box} {h x:ℝ} (hit:Traces s h x) :
    0 ≤ (s.m:ℝ)*(s.c+h*s.d)-s.j*s.d ∧
    (s.m:ℝ)*(s.a+h*s.b)-((s.j:ℝ)+1)*s.b ≤ 0:=by
  obtain ⟨a,c,l,r⟩:=hit
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)]
  · nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)]

theorem child_forms {n I i:ℕ} {h x:ℝ} (hi:i<256)
    (hit:Traces (mesh (n+8) (I*256+i)) h x) :
    0≤form (coeff (mesh n I) h) 256 i (vertex 8 (i+1)).1 (vertex 8 (i+1)).2 ∧
    form (coeff (mesh n I) h) 256 (i+1) (vertex 8 i).1 (vertex 8 i).2≤0:=by
  let w:=short 8 i
  let s:=mesh n I
  have ref:mesh 8 i=w.act root:=by simpa [w,mesh_zero] using mesh_word 0 0 8 i hi
  have a:(vertex 8 i).1=w.b:=by simpa [mesh,Word.act,root] using congrArg Box.a ref
  have b:(vertex 8 i).2=w.a+w.b:=by simpa [mesh,Word.act,root] using congrArg Box.b ref
  have c:(vertex 8 (i+1)).1=w.d:=by simpa [mesh,Word.act,root] using congrArg Box.c ref
  have d:(vertex 8 (i+1)).2=w.c+w.d:=by simpa [mesh,Word.act,root] using congrArg Box.d ref
  have m:w.m=256:=by simpa [mesh,Word.act,root] using (congrArg Box.m ref).symm
  have j:w.j=i:=by simpa [mesh,Word.act,root] using (congrArg Box.j ref).symm
  have eq:mesh (n+8) (I*256+i)=w.act s:=mesh_word n I 8 i hi
  obtain ⟨lo,up⟩:=signs (eq ▸ hit)
  rw [a,b,c,d,eval_form,eval_form]
  simp only [Word.act,m,j,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at lo up
  change 0 ≤ _ ∧ _ ≤ 0
  constructor
  · simpa only [Nat.cast_ofNat] using lo
  · push_cast
    dsimp only [s] at up
    linarith only [up]

noncomputable def children (h:ℝ) (n I:ℕ):Finset ℕ:=by
  classical
  exact (Finset.range 256).filter fun i=>∃ x:ℝ,Traces (mesh (n+8) (I*256+i)) h x

theorem children_le (h:ℝ) (n I:ℕ) : (children h n I).card≤64:=by
  classical
  apply arbitrary_capacity _ (coeff (mesh n I) h)
  · change 0<((vertex n I).2:ℝ);exact_mod_cast positive n I
  · change 0<((vertex n (I+1)).2:ℝ);exact_mod_cast positive n (I+1)
  · intro i hi
    obtain ⟨mem,⟨x,hit⟩⟩:=Finset.mem_filter.mp hi
    have small:=Finset.mem_range.mp mem
    exact ⟨small,child_forms small hit⟩
#print axioms children_le
end MinkowskiProjective.Shifted

