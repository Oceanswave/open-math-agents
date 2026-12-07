import CofactorBandR
import Chart337
import Chart353
import Chart401
import Chart409
import Chart433
import Chart449
import Chart457
import Chart521
import Chart569
import Chart577
import Chart593
import Chart601
import Chart617
import Chart641
import Chart673
namespace SmallCofactorBand
private theorem table : ∀ j : Fin 697, 337≤j.val → (∀ p∈j.val.primeFactors,p%8=1) → j.val∈([337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673] : List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3.H1 := by
  intro b k x y lo hi primes cop eq small
  have choices := table ⟨k,hi⟩ lo primes
  change k∈([337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor337.excluded (bound small (by decide)) cop eq
  · exact Cofactor353.excluded (bound small (by decide)) cop eq
  · exact Cofactor401.excluded (bound small (by decide)) cop eq
  · exact Cofactor409.excluded (bound small (by decide)) cop eq
  · exact Cofactor433.excluded (bound small (by decide)) cop eq
  · exact Cofactor449.excluded (bound small (by decide)) cop eq
  · exact Cofactor457.excluded (bound small (by decide)) cop eq
  · exact Cofactor521.excluded (bound small (by decide)) cop eq
  · exact Cofactor569.excluded (bound small (by decide)) cop eq
  · exact Cofactor577.excluded (bound small (by decide)) cop eq
  · exact Cofactor593.excluded (bound small (by decide)) cop eq
  · exact Cofactor601.excluded (bound small (by decide)) cop eq
  · exact Cofactor617.excluded (bound small (by decide)) cop eq
  · exact Cofactor641.excluded (bound small (by decide)) cop eq
  · exact Cofactor673.excluded (bound small (by decide)) cop eq
end SmallCofactorBand
