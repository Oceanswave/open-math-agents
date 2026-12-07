import BlockGain
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

def digits : ℕ→ℕ→List ℕ
  | 0,_=>[]
  | m+1,j=>(j%64)::digits m (j/64)

def area (n j : ℕ) := den n j*den n (j+1)

theorem total_gain (m j : ℕ) : ((digits m j).map (gain 6)).prod≤area (6*m) j := by
  induction m generalizing j with
  | zero=>simp only [digits,List.map_nil,List.prod_nil,Nat.mul_zero]
          exact Nat.mul_pos (positive _ _) (positive _ _)
  | succ m ih=>
    have rem : j%64<64:=Nat.mod_lt _ (by decide)
    have eq : 64*(j/64)+j%64=j := Nat.div_add_mod j 64
    have step:=expand6 (6*m) (j/64) (j%64) rem
    rw [eq] at step
    simp only [digits,List.map_cons,List.prod_cons,Nat.mul_succ,area] at *
    exact (Nat.mul_le_mul_left _ (ih (j/64))).trans step

theorem bounded_digit (m j : ℕ) : ∀ a∈digits m j,a<64 := by
  induction m generalizing j with
  | zero=>simp [digits]
  | succ m ih=>
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

theorem frequency_growth {m j v : ℕ} (freq : ∀ i<64,v≤(digits m j).count i) :
    2^(400*v)≤area (6*m) j := by
  let xs:=digits m j
  have sub : xs.toFinset⊆range 64 := fun a h=>mem_range.mpr (bounded_digit m j a (List.mem_toFinset.mp h))
  have eq : (xs.map (gain 6)).prod=∏ i∈range 64,(gain 6 i)^xs.count i := by
    rw [prod_list_map_count]
    apply prod_subset sub
    intro i _ off
    simp [List.count_eq_zero_of_not_mem (fun h=>off (List.mem_toFinset.mpr h))]
  have val : 2^400≤∏ i∈range 64,gain 6 i := by decide +kernel
  calc
    2^(400*v) = (2^400)^v := pow_mul _ _ _
    _ ≤ (∏ i∈range 64,gain 6 i)^v := Nat.pow_le_pow_left val v
    _ = ∏ i∈range 64,(gain 6 i)^v := by rw [Finset.prod_pow]
    _ ≤ ∏ i∈range 64,(gain 6 i)^xs.count i := by
      apply Finset.prod_le_prod'
      intro i hi
      apply Nat.pow_le_pow_right _ (freq i (mem_range.mp hi))
      simp [gain]
    _ = _ := eq.symm
    _ ≤ area (6*m) j := total_gain m j
end MinkowskiLocalSlopes.Mesh.Blocks
