import UniqueLiveJump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def single (n:ℕ) := ∃ j:ℕ,UniqueAt n j

theorem between_locks {s t:Box} {a z:ℕ} (source:Locked s) (target:Reach t)
    (sm:s.m=2^a) (tm:t.m=2^z) (nest:Nested s t) (n:ℕ) (lo:a ≤ n) (hi:n ≤ z):
    single n:=by
  let D:=2^(z-n)
  let j:=t.j/D
  have pos:0 < D:=by dsimp [D];positivity
  have scale:2^n*D=t.m:=by rw [tm,←pow_add];congr 1;omega
  have sz:t.j < t.m:=by
    obtain ⟨m,i,lt,rep⟩:=target
    rw [rep];exact lt
  have bound:j < 2^n:=(Nat.div_lt_iff_lt_mul pos).mpr (scale ▸ sz)
  let u:=mesh n j
  have L:j*D ≤ t.j:=Nat.div_mul_le_self _ _
  have R:t.j+1 ≤ (j+1)*D:=by
    have h:=Nat.div_add_mod t.j D
    have r:=Nat.mod_lt t.j pos
    dsimp [j];rw [Nat.add_mul,one_mul,Nat.mul_comm (t.j/D)];omega
  have up:2^a ≤ (2:ℕ)^n:=Nat.pow_le_pow_right (by decide) lo
  have left:=Nat.mul_le_mul_right s.b L
  have right:=Nat.mul_le_mul_right s.d R
  have l:j*s.b < 2^n*s.a:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=D)
    calc
      j*s.b*D = (j*D)*s.b:=by ring
      _ ≤ t.j*s.b:=left
      _ < t.m*s.a:=nest.2.1
      _ = 2^n*s.a*D:=by rw [←scale];ring
  have r:2^n*s.c < (j+1)*s.d:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=D)
    calc
      2^n*s.c*D = t.m*s.c:=by rw [←scale];ring
      _ < (t.j+1)*s.d:=nest.2.2
      _ ≤ ((j+1)*D)*s.d:=right
      _ = (j+1)*s.d*D:=by ring
  have fit:Nested s u:=⟨sm ▸ up,l,r⟩
  exact ⟨j,(locked_depth (lock source ⟨n,j,bound,rfl⟩ fit) (show u.m=2^n from rfl)).2⟩
end MinkowskiSeparation.CenterGrowth

