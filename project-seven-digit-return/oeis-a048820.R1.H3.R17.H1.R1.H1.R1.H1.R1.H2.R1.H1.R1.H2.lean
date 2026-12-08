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
theorem bounded_strip {b d q E M:ℤ} (lb:0≤b) (ld:0≤d) (lq:b≤q) (rq:d≤q)
    (small:8*q*|E| < M) : -M < (b+7*q)*E ∧ (d+7*q)*E < M := by
  have enclosed (i:ℤ) (pos : 0 ≤ i) (le : i ≤ q) : |(i+7*q)*E| < M:=by
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ i+7*q)]
    exact (mul_le_mul_of_nonneg_right (by omega : i+7*q ≤ 8*q) (abs_nonneg E)).trans_lt small
  exact ⟨(abs_lt.mp (enclosed b lb lq)).1,(abs_lt.mp (enclosed d ld rq)).2⟩
end SevenDigitArithmetic
open SevenDigitArithmetic
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  change (∀ k t:ℕ,13*2^(k+1) ≤ 2*t+1 → 2*t+1 ≤ 14*2^(k+1) → clearAt k t) →
    ∀ k t:ℕ,13*2^(k+1) ≤ 2*t+1 → 2*t+1 ≤ 14*2^(k+1) → floorAt k t
  intro clear_ k t lo hi
  unfold floorAt
  apply le_of_not_gt
  intro small
  apply clear_ k t lo hi
  let n:=5+k
  let q:=(V (n+1) (2*t+1)).2
  let E:ℤ:=((2*t+1:ℕ):ℤ)*q-(2:ℤ)^(n+1)*(V (n+1) (2*t+1)).1
  change 8*(q:ℤ)*|E| < (2:ℤ)^(n+1) at small
  change -(2:ℤ)^(n+1)<((V (n+1) (2*t)).2+7*(q:ℤ))*E ∧
    ((V (n+1) (2*t+2)).2+7*(q:ℤ))*E<(2:ℤ)^(n+1)
  have qsum:q=(V n t).2+(V n (t+1)).2:=congrArg Prod.snd (oddV n t)
  rw [evenV,show 2*t+2=2*(t+1) by omega,evenV]
  apply bounded_strip (by positivity) (by positivity) _ _ small
  · exact_mod_cast (by omega : (V n t).2 ≤ q)
  · exact_mod_cast (by omega : (V n (t+1)).2 ≤ q)
