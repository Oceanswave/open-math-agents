import CofactorSecondR
import ChartSet2713
import ChartSet2729
import ChartSet2753
import ChartSet2777
import ChartSet2801
import ChartSet2833
import ChartSet2857
import ChartSet2897
import ChartSet2953
import ChartSet2969
import ChartSet2993
import ChartSet3001
import ChartSet3041
import ChartSet3049
import ChartSet3089
import ChartSet3121
import ChartSet3137
import ChartSet3169
import ChartSet3209
import ChartSet3217
import ChartSet3257
import ChartSet3281
import ChartSet3313
import ChartSet3329
import ChartSet3361
namespace SecondCofactors2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 3377, 2705≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([2713, 2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 2993, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209, 3217, 3257, 3281, 3313, 3329, 3361]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1.H2 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([2713, 2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 2993, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209, 3217, 3257, 3281, 3313, 3329, 3361] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor2713.excluded (bound small (by decide)) cop eq
  · exact Cofactor2729.excluded (bound small (by decide)) cop eq
  · exact Cofactor2753.excluded (bound small (by decide)) cop eq
  · exact Cofactor2777.excluded (bound small (by decide)) cop eq
  · exact Cofactor2801.excluded (bound small (by decide)) cop eq
  · exact Cofactor2833.excluded (bound small (by decide)) cop eq
  · exact Cofactor2857.excluded (bound small (by decide)) cop eq
  · exact Cofactor2897.excluded (bound small (by decide)) cop eq
  · exact Cofactor2953.excluded (bound small (by decide)) cop eq
  · exact Cofactor2969.excluded (bound small (by decide)) cop eq
  · exact Cofactor2993.excluded (bound small (by decide)) cop eq
  · exact Cofactor3001.excluded (bound small (by decide)) cop eq
  · exact Cofactor3041.excluded (bound small (by decide)) cop eq
  · exact Cofactor3049.excluded (bound small (by decide)) cop eq
  · exact Cofactor3089.excluded (bound small (by decide)) cop eq
  · exact Cofactor3121.excluded (bound small (by decide)) cop eq
  · exact Cofactor3137.excluded (bound small (by decide)) cop eq
  · exact Cofactor3169.excluded (bound small (by decide)) cop eq
  · exact Cofactor3209.excluded (bound small (by decide)) cop eq
  · exact Cofactor3217.excluded (bound small (by decide)) cop eq
  · exact Cofactor3257.excluded (bound small (by decide)) cop eq
  · exact Cofactor3281.excluded (bound small (by decide)) cop eq
  · exact Cofactor3313.excluded (bound small (by decide)) cop eq
  · exact Cofactor3329.excluded (bound small (by decide)) cop eq
  · exact Cofactor3361.excluded (bound small (by decide)) cop eq
end SecondCofactors2
