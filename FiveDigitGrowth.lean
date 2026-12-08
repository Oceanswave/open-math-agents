import FrequentExpansion
import NormalCrossing
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
open Finset

def digits : ℕ→ℕ→List ℕ
  | 0,_=>[]
  | m+1,j=>(j%32)::digits m (j/32)

theorem expand5 (n j i:ℕ) (h:i<32):
    gain 5 i*area n j≤area (n+5) (32*j+i):=by
  change _≤(ds (n+5) (2^5*j+i)).1*(ds (n+5) (2^5*j+i)).2
  rw [at_block 5 n j i h]
  exact gain_le _ _ _ _

theorem total_gain (m j : ℕ) : ((digits m j).map (gain 5)).prod≤area (5*m) j := by
  induction m generalizing j with
  | zero=>simp only [digits,List.map_nil,List.prod_nil,Nat.mul_zero]
          exact Nat.mul_pos (positive _ _) (positive _ _)
  | succ m ih=>
    have rem : j%32<32:=Nat.mod_lt _ (by decide)
    have eq : 32*(j/32)+j%32=j := Nat.div_add_mod j 32
    have step:=expand5 (5*m) (j/32) (j%32) rem
    rw [eq] at step
    simp only [digits,List.map_cons,List.prod_cons,Nat.mul_succ,area] at *
    exact (Nat.mul_le_mul_left _ (ih (j/32))).trans step

theorem bounded_digit (m j : ℕ) : ∀ a∈digits m j,a<32 := by
  induction m generalizing j with
  | zero=>simp [digits]
  | succ m ih=>
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

theorem frequency_growth {m j v : ℕ} (freq : ∀ i<32,v≤(digits m j).count i) :
    2^(161*v)≤area (5*m) j := by
  let xs:=digits m j
  have sub : xs.toFinset⊆range 32 := fun a h=>mem_range.mpr (bounded_digit m j a (List.mem_toFinset.mp h))
  have eq : (xs.map (gain 5)).prod=∏ i∈range 32,(gain 5 i)^xs.count i := by
    rw [prod_list_map_count]
    apply prod_subset sub
    intro i _ off
    simp [List.count_eq_zero_of_not_mem (fun h=>off (List.mem_toFinset.mpr h))]
  have val : 2^161≤∏ i∈range 32,gain 5 i := by decide +kernel
  calc
    2^(161*v) = (2^161)^v := pow_mul _ _ _
    _ ≤ (∏ i∈range 32,gain 5 i)^v := Nat.pow_le_pow_left val v
    _ = ∏ i∈range 32,(gain 5 i)^v := by rw [Finset.prod_pow]
    _ ≤ ∏ i∈range 32,(gain 5 i)^xs.count i := by
      apply Finset.prod_le_prod'
      intro i hi
      apply Nat.pow_le_pow_right _ (freq i (mem_range.mp hi))
      simp [gain]
    _ = _ := eq.symm
    _ ≤ area (5*m) j := total_gain m j
noncomputable def digitCount (y:ℝ) (m i:ℕ):ℕ:=(digits m (indexAt y (5*m))).count i

def SimplyNormal32 (y:ℝ):Prop:=∀ i:Fin 32,
    Filter.Tendsto (fun m:ℕ=>(digitCount y m i:ℝ)/m) Filter.atTop (nhds (1/32:ℝ))

theorem cheap_rare {m j e:ℕ} (small:area (5*m) j<2^e):
    ∃ i:Fin 32,161*(digits m j).count i.val < e:=by
  by_contra! h
  let v:=(e+160)/161
  have freq:∀ i<32,v≤(digits m j).count i:=by
    intro i hi
    have p:=h ⟨i,hi⟩
    change e≤161*(digits m j).count i at p
    dsimp [v];omega
  have bound:=frequency_growth freq
  have ge:e≤161*v:=by dsimp [v];omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) ge).trans bound)) small

#print axioms frequency_growth
#print axioms cheap_rare
end MinkowskiLocalSlopes.Mesh.Blocks.Base32
