import RauzyBoundarySymbols
import BinaryRepeatApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

def zeroPrefix (s:ℕ→Bool):ℕ→ℤ
  | 0=>0
  | t+1=>zeroPrefix s t+if s t then 0 else 1

theorem zero_delta (s:ℕ→Bool) (b j:ℕ):
    subcounts (zeroPrefix s) b (j+1)-subcounts (zeroPrefix s) b j=if s (b+j) then 0 else 1:=by
  unfold subcounts;rw [←Nat.add_assoc,zeroPrefix];ring

theorem same_digit {s:ℕ→Bool} {a b j:ℕ}
    (old:subcounts (zeroPrefix s) a j=subcounts (zeroPrefix s) b j)
    (next:subcounts (zeroPrefix s) a (j+1)=subcounts (zeroPrefix s) b (j+1)):
    s (a+j)=s (b+j):=by
  have e:=congrArg₂ (fun x y:ℤ=>x-y) next old
  change subcounts (zeroPrefix s) a (j+1)-subcounts (zeroPrefix s) a j=subcounts (zeroPrefix s) b (j+1)-subcounts (zeroPrefix s) b j at e
  rw [zero_delta,zero_delta] at e
  cases l:s (a+j) <;> cases r:s (b+j) <;> simp_all

theorem same_state_digit {s:ℕ→Bool} {H:ℕ→ℤ} {L:ℕ} {k:ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix s) b t)
    {a b j:ℕ} (eq:H a=H b) (bound:j+1<L):s (a+j)=s (b+j):=by
  apply same_digit <;> rw [←read_ a _ (by omega),←read_ b _ (by omega),eq]

theorem block_of_agreement {s:ℕ→Bool} {a b n:ℕ} (eq:∀j<n,s (a+j)=s (b+j)):
    block s a n=block s b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [block.eq_2,block.eq_2,ih (fun j h=>eq _ (by omega)),eq n (by omega)]

theorem repeated_return_blocks {s:ℕ→Bool} {H:ℕ→ℤ} {L:ℕ} {k:ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix s) b t)
    {b q N:ℕ} (qp:0<q) (ql:q<L) (copies:∀i≤N,H (b+i*q)=H b):
    block s b (N*q)=block s (b+q) (N*q):=by
  apply block_of_agreement
  intro t small
  let i:=t/q
  let j:=t%q
  have il:i<N:=(Nat.div_lt_iff_lt_mul qp).mpr small
  have jl:j<q:=Nat.mod_lt _ qp
  have parts:j+i*q=t:=by dsimp[i,j];rw [Nat.mul_comm _ q];exact Nat.mod_add_div _ _
  have eq:(H (b+i*q))=H (b+(i+1)*q):=(copies i il.le).trans (copies (i+1) (by omega)).symm
  have symb:=same_state_digit read_ eq (j:=j) (by omega)
  rwa [show b+i*q+j=b+t by omega,show b+(i+1)*q+j=b+q+t by rw [Nat.add_mul,Nat.one_mul];omega] at symb

theorem return_cutoff {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃C:ℕ,∀ (H:ℕ→ℤ) (L:ℕ) (k:ℤ),
      (∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (bit x)) b t) →
      ∀b q N:ℕ,0<q → q<L → (∀i≤N,H (b+i*q)=H b) → (N+1)*q<b+2*q+C:=by
  obtain ⟨C,limit⟩:=bounded_repeat_excess xp bad
  refine ⟨C,fun H L k read_ b q N qp ql copies=>?_⟩
  have rep:=repeated_return_blocks read_ qp ql copies
  have bound:=limit b (b+q) (N*q) (by omega) rep
  rw [Nat.add_mul,Nat.one_mul];omega

#print axioms repeated_return_blocks
#print axioms return_cutoff
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

