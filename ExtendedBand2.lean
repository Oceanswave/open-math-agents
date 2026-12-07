import CofactorExtensionR
import ChartSet1201
import ChartSet1217
import ChartSet1241
import ChartSet1249
import ChartSet1289
import ChartSet1297
import ChartSet1321
import ChartSet1361
import ChartSet1409
import ChartSet1433
import ChartSet1481
import ChartSet1489
import ChartSet1513
namespace ExtendedCofactors2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 1553, 1201≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([1201, 1217, 1241, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1513]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1.H2 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([1201, 1217, 1241, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1513] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor1201.excluded (bound small (by decide)) cop eq
  · exact Cofactor1217.excluded (bound small (by decide)) cop eq
  · exact Cofactor1241.excluded (bound small (by decide)) cop eq
  · exact Cofactor1249.excluded (bound small (by decide)) cop eq
  · exact Cofactor1289.excluded (bound small (by decide)) cop eq
  · exact Cofactor1297.excluded (bound small (by decide)) cop eq
  · exact Cofactor1321.excluded (bound small (by decide)) cop eq
  · exact Cofactor1361.excluded (bound small (by decide)) cop eq
  · exact Cofactor1409.excluded (bound small (by decide)) cop eq
  · exact Cofactor1433.excluded (bound small (by decide)) cop eq
  · exact Cofactor1481.excluded (bound small (by decide)) cop eq
  · exact Cofactor1489.excluded (bound small (by decide)) cop eq
  · exact Cofactor1513.excluded (bound small (by decide)) cop eq
end ExtendedCofactors2
