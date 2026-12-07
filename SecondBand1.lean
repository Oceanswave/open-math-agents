import CofactorSecondR
import ChartSet2081
import ChartSet2089
import ChartSet2113
import ChartSet2129
import ChartSet2137
import ChartSet2153
import ChartSet2161
import ChartSet2273
import ChartSet2281
import ChartSet2297
import ChartSet2329
import ChartSet2377
import ChartSet2393
import ChartSet2417
import ChartSet2441
import ChartSet2473
import ChartSet2521
import ChartSet2593
import ChartSet2609
import ChartSet2617
import ChartSet2633
import ChartSet2657
import ChartSet2689
namespace SecondCofactors1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ v : Fin 2705, 2049≤v.val → (∀ p∈v.val.primeFactors,p%8=1) → v.val∈([2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2329, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2657, 2689]:List ℕ) := by decide +kernel
private theorem bound {b k v : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217) (max : 3088257489493360278725196965477359217≤(v+1)^3*k^2) : b≤v := by
  by_contra! bad
  exact (not_lt_of_ge (max.trans (Nat.mul_le_mul_right (k^2) (Nat.pow_le_pow_left bad 3)))) small

theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1.H1 := by
  intro b k x y lo hi primes cop eq small
  have choices:=table ⟨k,hi⟩ lo primes
  change k∈([2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2329, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2657, 2689] : List ℕ) at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cofactor2081.excluded (bound small (by decide)) cop eq
  · exact Cofactor2089.excluded (bound small (by decide)) cop eq
  · exact Cofactor2113.excluded (bound small (by decide)) cop eq
  · exact Cofactor2129.excluded (bound small (by decide)) cop eq
  · exact Cofactor2137.excluded (bound small (by decide)) cop eq
  · exact Cofactor2153.excluded (bound small (by decide)) cop eq
  · exact Cofactor2161.excluded (bound small (by decide)) cop eq
  · exact Cofactor2273.excluded (bound small (by decide)) cop eq
  · exact Cofactor2281.excluded (bound small (by decide)) cop eq
  · exact Cofactor2297.excluded (bound small (by decide)) cop eq
  · exact Cofactor2329.excluded (bound small (by decide)) cop eq
  · exact Cofactor2377.excluded (bound small (by decide)) cop eq
  · exact Cofactor2393.excluded (bound small (by decide)) cop eq
  · exact Cofactor2417.excluded (bound small (by decide)) cop eq
  · exact Cofactor2441.excluded (bound small (by decide)) cop eq
  · exact Cofactor2473.excluded (bound small (by decide)) cop eq
  · exact Cofactor2521.excluded (bound small (by decide)) cop eq
  · exact Cofactor2593.excluded (bound small (by decide)) cop eq
  · exact Cofactor2609.excluded (bound small (by decide)) cop eq
  · exact Cofactor2617.excluded (bound small (by decide)) cop eq
  · exact Cofactor2633.excluded (bound small (by decide)) cop eq
  · exact Cofactor2657.excluded (bound small (by decide)) cop eq
  · exact Cofactor2689.excluded (bound small (by decide)) cop eq
end SecondCofactors1
