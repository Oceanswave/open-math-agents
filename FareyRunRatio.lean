import MixedBadApproximation
namespace MinkowskiSeparation.MixedGrowth
theorem run_ratio (s:ℕ→Bool) (j k:ℕ):
    (s j=false → (pair s (j+1+k)).1 ≤ (k+1)*(pair s (j+1+k)).2) ∧
    (s j=true → (pair s (j+1+k)).2 ≤ (k+1)*(pair s (j+1+k)).1):=by
  induction k with
  | zero=>constructor <;> intro v <;> simp [pair.eq_2,v]
  | succ k ih=>
    change (_ → (pair s ((j+1+k)+1)).1 ≤ _*(pair s ((j+1+k)+1)).2) ∧
      (_ → (pair s ((j+1+k)+1)).2 ≤ _*(pair s ((j+1+k)+1)).1)
    rw [pair.eq_2]
    rcases ih with ⟨lo,hi⟩
    cases eq:s (j+1+k) <;> simp only [Bool.false_eq_true,if_false,if_true]
    all_goals constructor <;> intro v
    · have h:=lo v
      rw [Nat.succ_mul,Nat.mul_add];omega
    · have h:=hi v
      rw [Nat.succ_mul];omega
    · have h:=lo v
      rw [Nat.succ_mul];omega
    · have h:=hi v
      rw [Nat.succ_mul,Nat.mul_add];omega

theorem ratio_of_recent_mix {s:ℕ→Bool} {m B:ℕ} (mix:Mixed s m (m+B)):
    maxDen s (m+B) ≤ B*height s (m+B):=by
  obtain ⟨i,im,ie,iv⟩:=mix false
  obtain ⟨j,jm,je,jv⟩:=mix true
  have le1:=(run_ratio s i (m+B-(i+1))).1 iv
  have le2:=(run_ratio s j (m+B-(j+1))).2 jv
  rw [Nat.add_sub_of_le (by omega : i+1 ≤ m+B)] at le1
  rw [Nat.add_sub_of_le (by omega : j+1 ≤ m+B)] at le2
  have a:=le1.trans (Nat.mul_le_mul_right (pair s (m+B)).2 (show m+B-(i+1)+1 ≤ B by omega))
  have b:=le2.trans (Nat.mul_le_mul_right (pair s (m+B)).1 (show m+B-(j+1)+1 ≤ B by omega))
  unfold maxDen height
  rcases le_total (pair s (m+B)).1 (pair s (m+B)).2 with h|h
  · simpa only [max_eq_right h,min_eq_left h] using b
  · simpa only [max_eq_left h,min_eq_right h] using a

#print axioms run_ratio
#print axioms ratio_of_recent_mix
end MinkowskiSeparation.MixedGrowth
