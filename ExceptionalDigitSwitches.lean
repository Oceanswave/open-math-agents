import ExceptionalFareyGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

/-- Number of changes between adjacent digits of the first n digits. -/
def switches (s:ℕ→Bool):ℕ→ℕ
  | 0=>0
  | 1=>0
  | n+2=>switches s (n+1)+(if s n=s (n+1) then 0 else 1)

theorem switch_growth (s:ℕ→Bool) (n:ℕ):2^(switches s n)≤rayArea s n:=by
  induction n with
  | zero=>exact Nat.le_refl 1
  | succ n ih=>
    cases n with
    | zero=>rw [switches,pow_zero];exact (show 1≤1+1 by decide).trans (area_lower_linear s 1)
    | succ k=>
      rw [switches,pow_add]
      have mul:(2:ℕ)^(switches s (k+1))*2^(if s k=s (k+1) then 0 else 1) ≤
          rayArea s (k+1)*2^(if s k=s (k+1) then 0 else 1):=Nat.mul_le_mul_right _ ih
      apply mul.trans
      unfold rayArea
      simp only [pair.eq_2]
      cases a:s k <;> cases b:s (k+1) <;> simp [a,b] <;> nlinarith

theorem exceptional_switch_density {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x) (m:ℕ):
    ∃ N:ℕ,∀ n≥N,m*switches (bit x) n≤n:=by
  obtain ⟨N,bound⟩:=exceptional_area hf half fx li m
  refine ⟨N,fun n hn=>?_⟩
  have pow_:=(Nat.pow_le_pow_left (switch_growth (bit x) n) m).trans (bound n hn)
  rw [←pow_mul,Nat.mul_comm] at pow_
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow_

#print axioms switch_growth
#print axioms exceptional_switch_density
end MinkowskiSeparation.MixedGrowth

