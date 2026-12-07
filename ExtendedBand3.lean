import CofactorExtensionR
import ChartSet1553
import ChartSet1601
import ChartSet1609
import ChartSet1649
import ChartSet1657
import ChartSet1681
import ChartSet1697
import ChartSet1721
import ChartSet1753
import ChartSet1777
import ChartSet1801
import ChartSet1873
import ChartSet1889
import ChartSet1913
import ChartSet1921
import ChartSet1993
import ChartSet2017
namespace ExtendedCofactors3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 2049, 1553≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([1553, 1601, 1609, 1649, 1657, 1681, 1697, 1721, 1753, 1777, 1801, 1873, 1889, 1913, 1921, 1993, 2017]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1.H3 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([1553, 1601, 1609, 1649, 1657, 1681, 1697, 1721, 1753, 1777, 1801, 1873, 1889, 1913, 1921, 1993, 2017] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor1553.excluded (bound small (by decide)) cop eq
  · exact Cofactor1601.excluded (bound small (by decide)) cop eq
  · exact Cofactor1609.excluded (bound small (by decide)) cop eq
  · exact Cofactor1649.excluded (bound small (by decide)) cop eq
  · exact Cofactor1657.excluded (bound small (by decide)) cop eq
  · exact Cofactor1681.excluded (bound small (by decide)) cop eq
  · exact Cofactor1697.excluded (bound small (by decide)) cop eq
  · exact Cofactor1721.excluded (bound small (by decide)) cop eq
  · exact Cofactor1753.excluded (bound small (by decide)) cop eq
  · exact Cofactor1777.excluded (bound small (by decide)) cop eq
  · exact Cofactor1801.excluded (bound small (by decide)) cop eq
  · exact Cofactor1873.excluded (bound small (by decide)) cop eq
  · exact Cofactor1889.excluded (bound small (by decide)) cop eq
  · exact Cofactor1913.excluded (bound small (by decide)) cop eq
  · exact Cofactor1921.excluded (bound small (by decide)) cop eq
  · exact Cofactor1993.excluded (bound small (by decide)) cop eq
  · exact Cofactor2017.excluded (bound small (by decide)) cop eq
end ExtendedCofactors3
