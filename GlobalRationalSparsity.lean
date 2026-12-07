import SparseRationalApproximation
namespace MinkowskiProjective.Shifted
open Set OMA.S_oeis_a048820

theorem cumulative {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℚ) (k:ℕ)
    (bounds:∀ x∈S,(x:ℝ)∈Icc (0:ℝ) 1 ∧ x.den≤16^(k+1) ∧ |f x-x|≤1/(x.den:ℝ)^2) :
    S.card ≤ 2344*64^k:=by
  classical
  induction k generalizing S with
  | zero=>
    have one:=shell hf S 0 (by
      intro x hx
      obtain ⟨a,b,c⟩:=bounds x hx
      exact ⟨a,x.den_pos,b,c⟩)
    omega
  | succ k ih=>
    let A:=S.filter (fun x=>x.den≤16^(k+1))
    let B:=S.filter (fun x=>¬x.den≤16^(k+1))
    have lo:A.card≤2344*64^k:=by
      apply ih
      intro x hx
      obtain ⟨xS,h⟩:=Finset.mem_filter.mp hx
      exact ⟨(bounds x xS).1,h,(bounds x xS).2.2⟩
    have hi:B.card≤2307*64^(k+1):=by
      apply shell hf
      intro x hx
      obtain ⟨xS,h⟩:=Finset.mem_filter.mp hx
      exact ⟨(bounds x xS).1,by omega,(bounds x xS).2⟩
    have all:S⊆A∪B:=by
      intro x hx
      by_cases test:x.den≤16^(k+1)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,test⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,test⟩)
    have sum:=(Finset.card_le_card all).trans (Finset.card_union_le A B)
    rw [pow_succ] at hi ⊢
    omega

/-- A height-H census of the rational exceptions to inverse-square separation
has at most 2344 H^(3/2) elements, expressed without fractional powers. -/
theorem global_sparse {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℚ) {H:ℕ} (hp:0<H)
    (bounds:∀ x∈S,(x:ℝ)∈Icc (0:ℝ) 1 ∧ x.den≤H ∧ |f x-x|≤1/(x.den:ℝ)^2) :
    S.card^2 ≤ 2344^2*H^3:=by
  let k:=Nat.log 16 H
  have l:16^k≤H:=Nat.pow_log_le_self _ hp.ne'
  have u:H<16^(k+1):=Nat.lt_pow_succ_log_self (by decide) _
  have card:=cumulative hf S k (by
    intro x hx
    obtain ⟨a,b,c⟩:=bounds x hx
    exact ⟨a,b.trans u.le,c⟩)
  have ar:(64^k:ℕ)^2=(16^k)^3:=by
    calc
      (64^k:ℕ)^2 = (64^2)^k:=by simp only [←pow_mul,Nat.mul_comm k 2]
      _ = (16^3)^k:=by norm_num
      _ = (16^k)^3:=by simp only [←pow_mul,Nat.mul_comm k 3]
  have z:=Nat.pow_le_pow_left card 2
  rw [mul_pow,ar] at z
  exact z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 3))
#print axioms global_sparse
end MinkowskiProjective.Shifted

