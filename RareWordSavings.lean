import RareWordCount
open private MinkowskiLocalSlopes.Mesh.Blocks.mass_total from RareWordCount
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

theorem rare_card {i m B : ℕ} (word : i < 64) (depth : B ≤ m) :
    ((range (64^m)).filter (fun j=>(digits m j).count i ≤ B)).card*(31^B*32^(m-B)) ≤ 2047^m := by
  let E:=(range (64^m)).filter (fun j=>(digits m j).count i ≤ B)
  have cell (j : ℕ) (mem : j∈E) : 31^B*32^(m-B) ≤ wordMass i m j := by
    let c:=(digits m j).count i
    have le : c ≤ B := (mem_filter.mp mem).2
    have dm : m-c=(B-c)+(m-B) := by omega
    have mass:=(mass_formula i m j).1
    change wordMass i m j=31^c*32^(m-c) at mass
    rw [mass,dm,pow_add]
    have eq : 31^B=31^c*31^(B-c) := by rw [←pow_add];congr 1;omega
    rw [eq,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_left (by decide : 31 ≤ 32) _
  change E.card*_≤_
  calc
    _ = ∑ _j∈E,31^B*32^(m-B) := by simp
    _ ≤ ∑ j∈E,wordMass i m j := sum_le_sum cell
    _ ≤ ∑ j∈range (64^m),wordMass i m j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _ = _ := MinkowskiLocalSlopes.Mesh.Blocks.mass_total word _

theorem strict_saving : 2047^66 < 64^66*(31*32^65) := by decide +kernel

theorem sixty_six_blocks {i : ℕ} (word : i < 64) (B : ℕ) :
    ((range (64^(66*B))).filter (fun j=>(digits (66*B) j).count i ≤ B)).card*(31*32^65)^B ≤ (2047^66)^B := by
  have h:=rare_card (m:=66*B) (B:=B) word (by omega)
  rw [show 66*B-B=65*B by omega, pow_mul (32:ℕ), ←mul_pow, pow_mul (2047:ℕ)] at h
  exact h
end MinkowskiLocalSlopes.Mesh.Blocks

