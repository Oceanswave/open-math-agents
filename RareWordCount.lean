import RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

/-- Integer weight for a fixed six-bit word. Summing over all last words gives 2047. -/
def wordMass (i m j : ℕ) := ((digits m j).map fun d=>if d=i then 31 else 32).prod

private theorem stride (g : ℕ→ℕ) (s b : ℕ) :
    ∑ i∈range (s*b),g i = ∑ j∈range s,∑ k∈range b,g (j*b+k) := by
  induction s with
  | zero=>simp
  | succ s ih=>rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

private theorem mass_total {i : ℕ} (word : i<64) (m : ℕ) :
    ∑ j∈range (64^m),wordMass i m j=2047^m := by
  induction m with
  | zero=>simp [wordMass,digits]
  | succ m ih=>
    rw [pow_succ,stride]
    have flat (j : ℕ) : (∑ k∈range 64,wordMass i (m+1) (j*64+k))=2047*wordMass i m j := by
      have each (k : ℕ) (hk : k∈range 64) : wordMass i (m+1) (j*64+k)=(if k=i then 31 else 32)*wordMass i m j := by
        have less:=mem_range.mp hk
        simp [wordMass,digits,Nat.add_mod,Nat.mod_eq_of_lt less,show (j*64+k)/64=j by omega]
      rw [sum_congr rfl each,←Finset.sum_mul]
      have table : ∀ z : Fin 64, (∑ k∈range 64,if k=z.val then 31 else 32)=2047 := by decide +kernel
      rw [table ⟨i,word⟩]
    simp_rw [flat]
    rw [←Finset.mul_sum,ih,pow_succ,Nat.mul_comm]

theorem mass_formula (i m j : ℕ) :
    let c:=(digits m j).count i
    wordMass i m j=31^c*32^(m-c) ∧ c ≤ m := by
  induction m generalizing j with
  | zero=>simp [wordMass,digits]
  | succ m ih=>
    obtain ⟨before,fit⟩:=ih (j/64)
    have one : wordMass i (m+1) j=(if j%64=i then 31 else 32)*wordMass i m (j/64) := rfl
    let c:=(digits m (j/64)).count i
    change wordMass i m (j/64)=31^c*32^(m-c) at before
    change c ≤ m at fit
    by_cases same : j%64=i
    · have cnt : (digits (m+1) j).count i=c+1 := by simp [digits,List.count_cons,same,c]
      dsimp only
      rw [cnt,one,if_pos same,before,Nat.add_sub_add_right,pow_succ]
      exact ⟨by ring,by omega⟩
    · have cnt : (digits (m+1) j).count i=c := by simp [digits,List.count_cons,same,c]
      dsimp only
      rw [cnt,one,if_neg same,before,show m+1-c=m-c+1 by omega,pow_succ]
      exact ⟨by ring,by omega⟩
end MinkowskiLocalSlopes.Mesh.Blocks
