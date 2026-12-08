import QuarticPrimeSquareTails
namespace PowerfulEuclid.EqualityCase
open Finset

theorem large_reciprocal_squares (S:Finset ℕ) (B H:ℕ) (bp:0 < B) (fit:∀p∈S,B < p ∧ p≤H):
    ∑p∈S,(1:ℝ)/(p:ℝ)^2 ≤ 1/(B:ℝ):=by
  have sub:S⊆Ico (B+1) (B+1+(H+1)):=by
    intro p h;have :=fit p h;rw [mem_Ico];omega
  have step:=sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>by positivity : ∀p∈Ico (B+1) (B+1+(H+1)),p∉S → 0≤(1:ℝ)/(p:ℝ)^2)
  rw [sum_Ico_eq_sum_range] at step
  have tot:=shifted_square_bound B (H+1) bp
  have same:(∑i∈range (B+1+(H+1)-(B+1)),(1:ℝ)/(((B+1+i:ℕ):ℝ)^2))=
    ∑i∈range (H+1),(1:ℝ)/((i:ℝ)+(B+1))^2:=by
    simp only [Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_one]
    apply sum_congr rfl;intro i _;ring
  rw [same] at step
  exact step.trans (tot.trans (sub_le_self _ (by positivity)))

theorem square_tail_bound (B H:ℕ) (bp:0 < B):
    (Nat.card (squareTailBox B H):ℝ) ≤ 4*(H:ℝ)^2/(B:ℝ)+4*H*H.primeCounting+4*(2*H^2).primeCounting:=by
  let S:=squarePrimes B H
  have le1:(S.filter (· ≤ H)).card≤H.primeCounting:=by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨u,v⟩:=mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨v,(Nat.mem_primesLE.mp (mem_filter.mp u).1).2⟩
  have le2:S.card≤(2*H^2).primeCounting:=by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  have h1:((S.filter (· ≤ H)).card:ℝ)≤(H.primeCounting:ℝ):=by exact_mod_cast le1
  have h2:(S.card:ℝ)≤((2*H^2).primeCounting:ℝ):=by exact_mod_cast le2
  have summ:=large_reciprocal_squares S B (2*H^2) bp (fun p h=>⟨(mem_filter.mp h).2,(Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩)
  let F:=fun p:ℕ=>(Nat.card (primitiveDivBox H (p^2)):ℝ)
  have each (p:ℕ) (hp:p∈S):F p≤4*(H:ℝ)^2*(1/(p:ℝ)^2)+(if p≤H then 4*(H:ℝ) else 0)+4:=by
    have prime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    by_cases h:p≤H
    · rw [if_pos h,mul_one_div];dsimp [F];linarith only [prime_square_local_small (H:=H) prime]
    · rw [if_neg h,add_zero]
      have bound:F p≤4:=by dsimp [F];exact_mod_cast prime_square_local_large prime (by omega : H < p)
      have pos:(0:ℝ)≤4*(H:ℝ)^2*(1/(p:ℝ)^2):=by positivity
      linarith only [pos,bound]
  have sum_:=sum_le_sum each
  simp only [sum_add_distrib,←mul_sum] at sum_
  have ev:(∑p∈S,(if p≤H then 4*(H:ℝ) else 0))=((S.filter (· ≤ H)).card:ℝ)*(4*H):=by rw [←sum_filter];simp
  rw [ev,sum_const,nsmul_eq_mul] at sum_
  have bound:(Nat.card (squareTailBox B H):ℝ)≤∑p∈S,F p:=by dsimp only [S,F];exact_mod_cast square_tail_count B H
  have left:=mul_le_mul_of_nonneg_left summ (by positivity : (0:ℝ)≤4*(H:ℝ)^2)
  have mid:=mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ)≤4*(H:ℝ))
  rw [mul_one_div] at left
  linarith only [bound,sum_,left,mid,h2]

#print axioms square_tail_bound
end PowerfulEuclid.EqualityCase

