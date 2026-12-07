import Mathlib
namespace NoeFiniteCounts
open Finset
open scoped Classical

theorem split (P : ℕ→Prop) (a b : ℕ) :
    ((range (a+b)).filter P).card=((range a).filter P).card+((range b).filter (fun i=>P (a+i))).card := by
  have count (Q : ℕ→Prop) (s : Finset ℕ) : (s.filter Q).card=∑ x∈s,(if Q x then 1 else 0 : ℕ) := by
    rw [←sum_filter];simp
  rw [count,count,count,Finset.sum_range_add]

theorem residues (P : ℕ→Prop) (M len : ℕ) (pos : 0<M) :
    ((range len).filter P).card=∑ t∈range M,((range ((len+(M-1)-t)/M)).filter (fun i=>P (M*i+t))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun q : ℕ=>q%M) (t:=range M) (fun q _=>mem_range.mpr (Nat.mod_lt _ pos))]
  apply sum_congr rfl
  intro t ht
  have tr:=mem_range.mp ht
  have widths (i : ℕ) : i<(len+(M-1)-t)/M ↔ M*i+t<len := by
    rw [show i<(len+(M-1)-t)/M ↔ i+1≤(len+(M-1)-t)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
    omega
  apply card_bij (fun x _=>x/M)
  · intro x hx
    obtain ⟨mem,mod⟩:=mem_filter.mp hx
    obtain ⟨within,yes⟩:=mem_filter.mp mem
    have xl:=mem_range.mp within
    have ident:=Nat.mod_add_div x M
    have bnd:x/M<(len+(M-1)-t)/M := by
      apply (widths _).mpr
      omega
    exact mem_filter.mpr ⟨mem_range.mpr bnd,by rwa [show M*(x/M)+t=x by omega]⟩
  · intro x hx y hy eq
    have mx:=(mem_filter.mp hx).2
    have my:=(mem_filter.mp hy).2
    have a:=Nat.mod_add_div x M
    have b:=Nat.mod_add_div y M
    rw [eq] at a;omega
  · intro i hi
    obtain ⟨lim,yes⟩:=mem_filter.mp hi
    have cap:=mem_range.mp lim
    have within := (widths i).mp cap
    refine ⟨M*i+t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr within,yes⟩,?_⟩,?_⟩
    · simp [Nat.add_mod,Nat.mod_eq_of_lt tr]
    · rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt tr,Nat.zero_add]
end NoeFiniteCounts
