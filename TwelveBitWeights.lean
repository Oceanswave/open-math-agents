import RareWordCount
import FrequentExpansion
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Finset

def bisect (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,h=>h
  | n+1,l,h=>
    let m:=(l+h)/2
    if 4096^3≤g*m^3 then bisect g n l m else bisect g n m h

private theorem bisect_valid {g n l h : ℕ} (good : 4096^3≤g*h^3) :
    4096^3≤g*(bisect g n l h)^3 := by
  induction n generalizing l h with
  | zero=>exact good
  | succ n ih=>rw [bisect];split <;> apply ih <;> assumption

def W (i : ℕ) := bisect (gain 12 i) 12 0 4096

theorem weight_valid (i : ℕ) : 4096^3≤gain 12 i*(W i)^3 := by
  apply bisect_valid
  exact Nat.le_mul_of_pos_left _ (by simp [gain])

def total : ℕ→ℕ→ℕ
  | 0,s=>W s
  | d+1,s=>total d s+total d (s+2^d)

theorem total_sum (d s : ℕ) : total d s=∑ i∈range (2^d),W (s+i) := by
  induction d generalizing s with
  | zero=>simp [total]
  | succ d ih=>
    rw [total,show 2^(d+1)=2^d+2^d by rw [pow_succ];omega,Finset.sum_range_add,ih,ih]
    simp only [Nat.add_assoc]

def mass : ℕ→ℕ→ℕ
  | 0,_=>1
  | m+1,j=>W (j%4096)*mass m (j/4096)

theorem growth (m j : ℕ) : 4096^(3*m)≤area (12*m) j*(mass m j)^3 := by
  induction m generalizing j with
  | zero=>simp [mass,area,den,vertex];split <;> decide
  | succ m ih=>
    have base:=ih (j/4096)
    have now:=weight_valid (j%4096)
    have areaStep : gain 12 (j%4096)*area (12*m) (j/4096)≤area (12*(m+1)) j := by
      obtain h:=at_block 12 (12*m) (j/4096) (j%4096) (Nat.mod_lt _ (by decide))
      have inc:=gain_le 12 (j%4096) (den (12*m) (j/4096)) (den (12*m) (j/4096+1))
      change _≤((mat 12 (j%4096)).act (ds (12*m) (j/4096))).1*((mat 12 (j%4096)).act (ds (12*m) (j/4096))).2 at inc
      rw [←h,show 2^12*(j/4096)+j%4096=j from Nat.div_add_mod j 4096] at inc
      exact (show 12*(m+1)=12*m+12 by omega) ▸ inc
    rw [Nat.mul_succ,pow_add,mass,mul_pow]
    calc
      _ ≤ (area (12*m) (j/4096)*(mass m (j/4096))^3)*(gain 12 (j%4096)*(W (j%4096))^3) := Nat.mul_le_mul base now
      _ = (gain 12 (j%4096)*area (12*m) (j/4096))*((W (j%4096))^3*(mass m (j/4096))^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ areaStep
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
