import CertifiedSignedScan
import SingleForkTest
import SingleForkWitness
import PersistentMediantApproximation
namespace MinkowskiSeparation.Bisection
open OMA.S_oeis_a048820

def passes (s:Registers):Prop:=0 < margin s ∧ min s.1 s.2.1 ≤ (2:ℤ)^lifeTest s*margin s

theorem five_sharp_iff : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,3000000 ≤ 16+n → passes (registers n) → ∃ t:ℕ,extinct t (other (registers n))=true:=by
  rw [five_iff]
  constructor
  · intro all n _ _;exact all n
  · intro rest n
    by_cases early:16+n < 3000000
    · exact ⟨1,(certified_scan n early).2⟩
    · by_contra no
      apply no (rest n (by omega) (persistent_test n ?_))
      intro t
      cases eq:extinct t (other (registers n)) with
      | false=>rfl
      | true=>exact (no ⟨t,eq⟩).elim

theorem product_approximation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n k:ℕ)
    (keep:persistent (other (registers n)))
    (large:(2:ℤ)^(17+n+k) < (registers n).1*(registers n).2.1):
    (k:ℝ)*(medDen n:ℝ)^2*|f (medPoint n)-medPoint n| ≤ 1:=
  persistent_approximation hf n k keep (guaranteed_thin n k large)
#print axioms five_sharp_iff
#print axioms product_approximation
end MinkowskiSeparation.Bisection

