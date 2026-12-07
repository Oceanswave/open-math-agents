import TwelveBitWeights
open private MinkowskiLocalSlopes.Mesh.Blocks.stride from RareWordCount
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Finset

set_option maxRecDepth 60000 in
set_option maxHeartbeats 65000000 in
theorem alphabet : total 12 0=877270 := by decide +kernel

theorem mass_sum (m : ℕ) : ∑ j∈range (4096^m),mass m j=877270^m := by
  induction m with
  | zero=>simp [mass]
  | succ m ih=>
    rw [pow_succ,MinkowskiLocalSlopes.Mesh.Blocks.stride]
    have flat (j : ℕ) : ∑ k∈range 4096,mass (m+1) (j*4096+k)=877270*mass m j := by
      have term (k : ℕ) (hk : k∈range 4096) : mass (m+1) (j*4096+k)=W k*mass m j := by
        have less:=mem_range.mp hk
        simp [mass,Nat.add_mod,Nat.mod_eq_of_lt less,show (j*4096+k)/4096=j by omega]
      rw [sum_congr rfl term,←Finset.sum_mul]
      have sumW : ∑ k∈range 4096,W k=877270 := by simpa only [Nat.zero_add,show (2:ℕ)^12=4096 by decide] using (total_sum 12 0).symm.trans alphabet
      rw [sumW]
    simp_rw [flat]
    rw [←Finset.mul_sum,ih,pow_succ,Nat.mul_comm]

def poly (m : ℕ) := 16*(12*m+12)^3

def badPrefixes (m : ℕ) := (range (4096^m)).filter fun j=>256^m≤poly m*mass m j

theorem card_estimate (m : ℕ) : (badPrefixes m).card*256^m≤poly m*877270^m := by
  calc
    _ = ∑ _j∈badPrefixes m,256^m := by simp
    _ ≤ ∑ j∈badPrefixes m,poly m*mass m j := sum_le_sum (fun _ h=> (mem_filter.mp h).2)
    _ ≤ ∑ j∈range (4096^m),poly m*mass m j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _ = _ := by rw [←Finset.mul_sum,mass_sum]

theorem bad_of_area {n j : ℕ} (small : area n j≤(n+1)^8*2^n) :
    let m:=n/12
    256^m≤poly m*mass m (j/2^(n%12)) := by
  let m:=n/12
  let J:=j/2^(n%12)
  have id : 12*m+n%12=n:=Nat.div_add_mod _ _
  have start:=area_ancestor (12*m) (n%12) j
  rw [id] at start
  have bound:= (growth m J).trans (Nat.mul_le_mul_right _ (start.trans small))
  have a : n+1≤12*m+12:=by dsimp [m];omega
  have b : n≤12*m+12:=by omega
  have pp := Nat.mul_le_mul (Nat.pow_le_pow_left a 8) (Nat.pow_le_pow_right (by decide : 1≤2) b)
  have nine : (12*m+12)^8≤(12*m+12)^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have pp':=Nat.mul_le_mul_right (2^(12*m+12)) nine
  have result:=bound.trans (Nat.mul_le_mul_right _ (pp.trans pp'))
  have cancel : (16^m*256^m)^3≤(16^m*(poly m*mass m J))^3 := by
    calc
      _ = 4096^(3*m) := by rw [←mul_pow,show (16:ℕ)*256=4096 by decide,←pow_mul,Nat.mul_comm m 3]
      _ ≤ _ := result.trans_eq (by
        rw [pow_add,pow_mul (2:ℕ) 12 m]
        unfold poly
        rw [mul_pow,mul_pow,mul_pow,←pow_mul (16:ℕ) m 3, Nat.mul_comm m 3,pow_mul,
          ←pow_mul (12*m+12:ℕ) 3 3]
        ring)
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp cancel) (by positivity)
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
