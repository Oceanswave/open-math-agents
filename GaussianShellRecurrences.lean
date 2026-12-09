import GaussianShellFactors
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset
open scoped Classical

theorem filtered_square_factor (p n:ℕ) (P:0<p) {γ:GaussianInt} (U:γ∈shell (p*p)):
    ((shell (p*n)).filter fun z=>γ∣z)=if p∣n then scaled γ (shell (n/p)) else ∅:=by
  classical
  split_ifs with divides
  · have index:p*n=p*p*(n/p):=by rw [mul_assoc,Nat.mul_div_cancel' divides]
    ext z
    rw [mem_filter,index,mem_scaled_shell (Nat.mul_pos P P) U]
  · apply eq_empty_iff_forall_notMem.mpr
    intro z H
    obtain ⟨Z,v,rfl⟩:=mem_filter.mp H
    have eq:=(mem_shell.mp Z).1
    rw [Zsqrtd.norm_mul,(mem_shell.mp U).1,Nat.cast_mul,Nat.cast_mul,mul_assoc] at eq
    have pos:(p:ℤ)≠0:=by exact_mod_cast P.ne'
    have val:=mul_left_cancel₀ pos eq
    apply divides
    refine ⟨v.norm.natAbs,?_⟩
    simpa [Int.natAbs_mul] using congrArg Int.natAbs val.symm

theorem sum_scaled {γ:GaussianInt} (N:γ≠0) (n:ℕ):
    ∑z∈scaled γ (shell n),z=γ*coefficient n:=by
  classical
  rw [scaled,sum_image]
  · simp [coefficient,mul_sum]
  · exact fun _ _ _ _ H=>mul_left_cancel₀ N H

theorem shell_nonzero {p:ℕ} {α:GaussianInt} (hp:0<p) (H:α∈shell p):α≠0:=by
  rintro rfl
  have E:=(mem_shell.mp H).1
  simp at E
  omega

noncomputable def backTerm (γ:GaussianInt) (p n:ℕ):GaussianInt:=if p∣n then γ*coefficient (n/p) else 0

theorem sum_square_factor (p n:ℕ) (P:0<p) {γ:GaussianInt} (U:γ∈shell (p*p)):
    ∑z∈((shell (p*n)).filter fun z=>γ∣z),z=backTerm γ p n:=by
  classical
  rw [filtered_square_factor p n P U]
  by_cases H:p∣n
  · simp [H,backTerm,sum_scaled (shell_nonzero (Nat.mul_pos P P) U)]
  · simp [H,backTerm]

theorem split_shell_coefficient {α:GaussianInt} {p:ℕ} (hp:p.Prime) (S:p%4=1) (H:α∈shell p)
    (im:α.im≠0) (n:ℕ):
    coefficient (p*n)=(α+star α)*coefficient n-backTerm (p:GaussianInt) p n:=by
  classical
  let A:=scaled α (shell n)
  let B:=scaled (star α) (shell n)
  have both:A∩B=(shell (p*n)).filter (fun z=>(p:GaussianInt)∣z):=by
    ext z
    simp only [A,B,mem_inter,mem_filter,mem_scaled_shell hp.pos H,mem_scaled_shell hp.pos (star_mem_shell.mpr H)]
    rw [←split_intersection_factor hp H im]
    tauto
  have U:(p:GaussianInt)∈shell (p*p):=by
    apply mem_shell.mpr
    exact ⟨by simp [Zsqrtd.norm_natCast],by change (p:ℤ)%4=1 ∧ (0:ℤ)%2=0;omega⟩
  have formula:(∑z∈A∪B,z)+(∑z∈A∩B,z)=(∑z∈A,z)+(∑z∈B,z):=sum_union_inter
  rw [both,sum_square_factor p n hp.pos U,←split_shell_union hp H n] at formula
  change _+_= (∑z∈scaled α (shell n),z)+(∑z∈scaled (star α) (shell n),z) at formula
  rw [sum_scaled (shell_nonzero hp.pos H),sum_scaled (shell_nonzero hp.pos (star_mem_shell.mpr H))] at formula
  unfold coefficient at ⊢
  rw [add_mul]
  unfold coefficient at formula
  linear_combination formula

theorem inert_shell_coefficient {p:ℕ} (hp:p.Prime) (I:p%4=3) (n:ℕ):
    coefficient (p*n)=backTerm (-(p:GaussianInt)) p n:=by
  classical
  let : Fact p.Prime:=⟨hp⟩
  have prime:=GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p I
  have U:(-(p:GaussianInt))∈shell (p*p):=by
    apply mem_shell.mpr
    exact ⟨by simp [Zsqrtd.norm_natCast],by change (-(p:ℤ))%4=1 ∧ (-(0:ℤ))%2=0;omega⟩
  have every:∀z∈shell (p*n), -(p:GaussianInt)∣z:=by
    intro z H
    have d:(p:GaussianInt)∣z*star z:=by rw [product_star H,Nat.cast_mul];exact dvd_mul_right _ _
    rcases prime.dvd_or_dvd d with left|right
    · simpa using left
    · obtain ⟨v,V⟩:=right
      have A:z=(p:GaussianInt)*star v:=by simpa [mul_comm] using congrArg star V
      exact neg_dvd.mpr ⟨_,A⟩
  have F:=sum_square_factor p n hp.pos U
  rw [filter_true_of_mem every] at F
  exact F

#print axioms split_shell_coefficient
#print axioms inert_shell_coefficient
end PowerfulEuclid.CoefficientGrowth.GaussianShells
