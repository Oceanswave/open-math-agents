import CofactorSecondR
import ChartSet3433
import ChartSet3449
import ChartSet3457
import ChartSet3529
import ChartSet3593
import ChartSet3617
import ChartSet3649
import ChartSet3673
import ChartSet3697
import ChartSet3761
import ChartSet3769
import ChartSet3793
import ChartSet3833
import ChartSet3881
import ChartSet3889
import ChartSet3929
import ChartSet3961
import ChartSet3977
import ChartSet4001
import ChartSet4049
import ChartSet4057
import ChartSet4073
namespace SecondCofactors3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 4097, 3377≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([3433, 3449, 3457, 3529, 3593, 3617, 3649, 3673, 3697, 3761, 3769, 3793, 3833, 3881, 3889, 3929, 3961, 3977, 4001, 4049, 4057, 4073]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1.H3 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([3433, 3449, 3457, 3529, 3593, 3617, 3649, 3673, 3697, 3761, 3769, 3793, 3833, 3881, 3889, 3929, 3961, 3977, 4001, 4049, 4057, 4073] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor3433.excluded (bound small (by decide)) cop eq
  · exact Cofactor3449.excluded (bound small (by decide)) cop eq
  · exact Cofactor3457.excluded (bound small (by decide)) cop eq
  · exact Cofactor3529.excluded (bound small (by decide)) cop eq
  · exact Cofactor3593.excluded (bound small (by decide)) cop eq
  · exact Cofactor3617.excluded (bound small (by decide)) cop eq
  · exact Cofactor3649.excluded (bound small (by decide)) cop eq
  · exact Cofactor3673.excluded (bound small (by decide)) cop eq
  · exact Cofactor3697.excluded (bound small (by decide)) cop eq
  · exact Cofactor3761.excluded (bound small (by decide)) cop eq
  · exact Cofactor3769.excluded (bound small (by decide)) cop eq
  · exact Cofactor3793.excluded (bound small (by decide)) cop eq
  · exact Cofactor3833.excluded (bound small (by decide)) cop eq
  · exact Cofactor3881.excluded (bound small (by decide)) cop eq
  · exact Cofactor3889.excluded (bound small (by decide)) cop eq
  · exact Cofactor3929.excluded (bound small (by decide)) cop eq
  · exact Cofactor3961.excluded (bound small (by decide)) cop eq
  · exact Cofactor3977.excluded (bound small (by decide)) cop eq
  · exact Cofactor4001.excluded (bound small (by decide)) cop eq
  · exact Cofactor4049.excluded (bound small (by decide)) cop eq
  · exact Cofactor4057.excluded (bound small (by decide)) cop eq
  · exact Cofactor4073.excluded (bound small (by decide)) cop eq
end SecondCofactors3
