import SplitChainCertificate
import TwoSidedFiniteCriterion
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords

def everySplitEscapes : Prop := ∀ n i:ℕ, splitCandidate n i →
  ∃rs:List (ℕ×ℕ),failedChain (mesh n i) rs=true

theorem unique_iff_certificates {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬twoLower f ↔ everySplitEscapes:=by
  rw [twoLower_iff_local_images hf]
  constructor
  · intro no n i cand
    apply (integer_split_escape cand.1 hf).mp
    by_contra! stay
    exact no ⟨n,i,cand,stay⟩
  · rintro all_ ⟨n,i,cand,stay⟩
    obtain ⟨k,out⟩:=(integer_split_escape cand.1 hf).mpr (all_ n i cand)
    exact out (stay k)

theorem five_iff_certificates:(type_of% @OMA.S_oeis_a048820.main) ↔ everySplitEscapes:=by
  rw [five_iff_signed_covers]
  constructor
  · intro covers
    let hf:=MinkowskiConstruction.exists_question
    exact (unique_iff_certificates hf).mp ((unique_iff_signed_covers hf).mpr (covers _ hf))
  · intro certs f hf
    exact (unique_iff_signed_covers hf).mp ((unique_iff_certificates hf).mpr certs)
#print axioms five_iff_certificates
end MinkowskiSeparation.LevelTest
