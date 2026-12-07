import OneSidedFixedBound
import RationalJumpWord
open private MinkowskiSeparation.Jump.composition from RationalJumpWord
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def weight (w:Word) := max (w.a+w.b) (w.c+w.d)
def denMax (s:Box) := max s.b s.d

private theorem act_l (s:Box) : lbit.act s=s.left := by simp [lbit,Word.act,Box.left,Nat.mul_comm]
private theorem act_r (s:Box) : rbit.act s=s.right := by simp [rbit,Word.act,Box.right,Nat.mul_comm]
theorem mesh_word (m I n j:ℕ) (hi:j<2^n) : mesh (m+n) (I*2^n+j)=(short n j).act (mesh m I) := by
  induction n generalizing j with
  | zero=>
    have : j=0:=by simpa using hi
    subst j;simp [short,unit,Word.act,mesh]
  | succ n ih=>
    have prev : j/2<2^n:=by rw [pow_succ] at hi;omega
    rw [short,MinkowskiSeparation.Jump.composition]
    split
    next even=>
      rw [act_l,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2):=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_left _ _
    next odd=>
      rw [act_r,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2)+1:=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_right _ _

theorem weight_bound (n k:ℕ) : weight (short n k)≤2^n := by
  induction n generalizing k with
  | zero=>change 1≤1; exact le_rfl
  | succ n ih=>
    have prev:=ih (k/2)
    unfold weight at prev
    have x:=((le_max_left ..).trans prev)
    have y:=((le_max_right ..).trans prev)
    rw [short,pow_succ]
    split <;> simp [weight,Word.merge,lbit,rbit] <;> omega

theorem act_bound (w:Word) (s:Box) : denMax (w.act s)≤weight w*denMax s := by
  unfold denMax weight
  apply max_le
  · calc
      _ ≤ max s.b s.d*w.a+max s.b s.d*w.b:=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
      _=(w.a+w.b)*max s.b s.d:=by ring
      _≤_:=Nat.mul_le_mul_right _ (le_max_left ..)
  · calc
      _ ≤ max s.b s.d*w.c+max s.b s.d*w.d:=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
      _=(w.c+w.d)*max s.b s.d:=by ring
      _≤_:=Nat.mul_le_mul_right _ (le_max_right ..)

def Positive (w:Word) := 0<w.a ∧ 0<w.b ∧ 0<w.c ∧ 0<w.d
theorem act_lower {w:Word} (h:Positive w) (s:Box) :
    denMax s≤(w.act s).b ∧ denMax s≤(w.act s).d := by
  obtain ⟨a,b,c,d⟩:=h
  have A:=Nat.mul_le_mul_left s.b a
  have B:=Nat.mul_le_mul_left s.d b
  have C:=Nat.mul_le_mul_left s.b c
  have D:=Nat.mul_le_mul_left s.d d
  change max s.b s.d ≤ s.b*w.a+s.d*w.b ∧ max s.b s.d ≤ s.b*w.c+s.d*w.d
  simp only [Nat.mul_one] at A B C D
  constructor <;> apply max_le <;> omega

def Test (w k:ℕ) := let t:=2^(11-k)
  Positive (short k (w/t)) ∧ t≤4*(w%t) ∧ 4*(w%t+1)≤3*t
instance {w k} : Decidable (Test w k) := by unfold Test Positive;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem certificate : ∀ w:Fin 2048, (weight (short 11 w.val))^2≤2048 ∨ ∃ k:Fin 10,Test w.val k.val := by
  decide +kernel

theorem global_cap {n i:ℕ} (hi:i<2^n) : denMax (mesh n i)≤2^n := by
  have word:=mesh_word 0 0 n i hi
  simp only [Nat.zero_add,Nat.zero_mul] at word
  rw [word]
  have h:=act_bound (short n i) (mesh 0 0)
  have one : denMax (mesh 0 0)=1:=rfl
  rw [one,Nat.mul_one] at h
  exact h.trans (weight_bound ..)
end MinkowskiSeparation.CenterGrowth

