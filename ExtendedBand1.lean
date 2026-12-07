import CofactorExtensionR
import ChartSet697
import ChartSet761
import ChartSet769
import ChartSet809
import ChartSet857
import ChartSet881
import ChartSet929
import ChartSet937
import ChartSet953
import ChartSet977
import ChartSet1009
import ChartSet1033
import ChartSet1049
import ChartSet1097
import ChartSet1129
import ChartSet1153
import ChartSet1193
namespace ExtendedCofactors1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 1201, 697≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([697, 761, 769, 809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1.H1 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([697, 761, 769, 809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor697.excluded (bound small (by decide)) cop eq
  · exact Cofactor761.excluded (bound small (by decide)) cop eq
  · exact Cofactor769.excluded (bound small (by decide)) cop eq
  · exact Cofactor809.excluded (bound small (by decide)) cop eq
  · exact Cofactor857.excluded (bound small (by decide)) cop eq
  · exact Cofactor881.excluded (bound small (by decide)) cop eq
  · exact Cofactor929.excluded (bound small (by decide)) cop eq
  · exact Cofactor937.excluded (bound small (by decide)) cop eq
  · exact Cofactor953.excluded (bound small (by decide)) cop eq
  · exact Cofactor977.excluded (bound small (by decide)) cop eq
  · exact Cofactor1009.excluded (bound small (by decide)) cop eq
  · exact Cofactor1033.excluded (bound small (by decide)) cop eq
  · exact Cofactor1049.excluded (bound small (by decide)) cop eq
  · exact Cofactor1097.excluded (bound small (by decide)) cop eq
  · exact Cofactor1129.excluded (bound small (by decide)) cop eq
  · exact Cofactor1153.excluded (bound small (by decide)) cop eq
  · exact Cofactor1193.excluded (bound small (by decide)) cop eq
end ExtendedCofactors1
