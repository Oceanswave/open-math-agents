import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
namespace SevenDigitArithmetic
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem evenV (n t:ℕ):V (n+1) (2*t)=V n t:=by
  simp [V]
theorem oddV (n t:ℕ):V (n+1) (2*t+1)=((V n t).1+(V n (t+1)).1,(V n t).2+(V n (t+1)).2):=by
  have a:(2*t+1)%2=1:=by omega
  have b:(2*t+1)/2=t:=by omega
  simp [V,a,b]
def clearAt (k t:ℕ) : Prop := let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;¬(-M<((V n (2*t)).2+7*(q:ℤ))*E ∧ ((V n (2*t+2)).2+7*(q:ℤ))*E<M)
def floorAt (k t:ℕ) : Prop := let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;M≤8*(q:ℤ)*|E|
end SevenDigitArithmetic
open SevenDigitArithmetic
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  change (∀ k t:ℕ,13*2^(k+1) ≤ 2*t+1 → 2*t+1 ≤ 14*2^(k+1) → floorAt k t) → _
  intro odd
  change ∀ k j:ℕ,13*2^k≤j → j≤14*2^k →
    (2:ℤ)^(5+k)≤8*((V (5+k) j).2:ℤ)*|(j:ℤ)*(V (5+k) j).2-(2:ℤ)^(5+k)*(V (5+k) j).1|
  intro k
  induction k with
  | zero=>
    intro j lo hi
    norm_num at lo hi
    rcases (show j=13 ∨ j=14 by omega) with rfl|rfl <;> decide +kernel
  | succ k ih=>
    intro j lo hi
    let t:=j/2
    rcases Nat.mod_two_eq_zero_or_one j with even|left
    · have eq:j=2*t:=by dsimp[t];omega
      rw [eq] at lo hi ⊢
      have l:13*2^k≤t:=by rw [pow_succ] at lo;omega
      have h:t≤14*2^k:=by rw [pow_succ] at hi;omega
      have before:=ih t l h
      change (2:ℤ)^((5+k)+1) ≤ 8*((V ((5+k)+1) (2*t)).2:ℤ)*|((2*t:ℕ):ℤ)*(V ((5+k)+1) (2*t)).2-(2:ℤ)^((5+k)+1)*(V ((5+k)+1) (2*t)).1|
      rw [evenV,pow_succ]
      push_cast
      have id (u q p M:ℤ):2*u*q-M*2*p=2*(u*q-M*p):=by ring
      rw [id,abs_mul]
      rw [abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
      linarith only [before]
    · have eq:j=2*t+1:=by dsimp[t];omega
      rw [eq] at lo hi ⊢
      exact odd k t lo hi
