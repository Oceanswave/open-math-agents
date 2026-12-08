import QuarticExpectedValue
namespace PowerfulEuclid.EqualityCase
open Finset
def cappedValuation (p n t:ℕ):ℕ:=∑k∈range n,if p^(k+1)∣t then 1 else 0

theorem box_at_precision {p n k:ℕ} (hp:p.Prime) (small:k≤n):
    Nat.card (ResidueBox (p^n) (p^k))=allNumber p k*(p^(n-k))^2:=by
  haveI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  have eq:p^n=p^(n-k)*p^k:=by rw [←pow_add,Nat.sub_add_cancel small]
  conv_lhs=>rw [eq]
  rw [residue_box_count (pow_pos hp.pos k),Nat.card_congr (residuePairs (p^k)),local_pair_number hp]

theorem survival_at_precision {p n k:ℕ} (hp:p.Prime) (small:k≤n):
    (Nat.card (ResidueBox (p^n) (p^k)):ℚ)/(p:ℚ)^(2*n)=survival p k:=by
  rw [box_at_precision hp small]
  have pow_:2*n=2*k+2*(n-k):=by omega
  rw [pow_,pow_add,survival]
  push_cast
  rw [Nat.mul_comm 2 (n-k),pow_mul]
  have pos:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  field_simp
  rw [pow_mul]

private theorem residue_indicators (p n k:ℕ):
    (∑ z:Fin (p^n) × Fin (p^n),if p^k∣z.1.val^4+z.2.val^4 then 1 else 0)=Nat.card (ResidueBox (p^n) (p^k)):=by
  classical
  rw [sum_boole]
  change _=Nat.card {z:Fin (p^n) × Fin (p^n) // p^k∣z.1.val^4+z.2.val^4}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem sum_survival (p n:ℕ):truncatedMean p n=∑ k∈range n,survival p (k+1):=by
  induction n with
  | zero=>simp [truncatedMean]
  | succ n ih=>rw [truncatedMean,ih,sum_range_succ]

theorem actual_residue_mean {p:ℕ} (hp:p.Prime) (n:ℕ):
    ((∑ z:Fin (p^n) × Fin (p^n),cappedValuation p n (z.1.val^4+z.2.val^4):ℕ):ℚ)/(p:ℚ)^(2*n)=truncatedMean p n:=by
  simp only [cappedValuation]
  rw [sum_comm]
  simp only [residue_indicators,Nat.cast_sum,sum_div,sum_survival]
  apply sum_congr rfl
  intro k hk
  exact survival_at_precision hp (by have :=mem_range.mp hk;omega)

#print axioms box_at_precision
#print axioms actual_residue_mean
end PowerfulEuclid.EqualityCase

