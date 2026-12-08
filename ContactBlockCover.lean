import TransientOverlap
import TangentDigitBlocks
namespace MinkowskiSeparation.ContactLanguage
open MinkowskiSeparation.MixedGrowth.Chords

def wordEdge (n u v : ℕ) : Bool := decide (u % (2^n) = v / 2)

theorem word_step (s : ℕ → Bool) (j n : ℕ) :
    wordEdge n (block s j (n+1)) (block s (j+1) (n+1)) = true := by
  unfold wordEdge
  apply decide_eq_true
  have pre := block_append s j 1 n
  have less := block_lt s (j+1) n
  rw [show n+1=1+n by omega] at *
  rw [pre,Nat.mul_add_mod, Nat.mod_eq_of_lt less]
  rw [show 1+n=n+1 by omega,block]
  split <;> omega

theorem digit_factor_cover (s : ℕ → Bool) (T n h : ℕ) (W : Finset ℕ)
    (mem : ∀ j, block s (T+j) (n+1) ∈ W) :
    ∃ A : Finset ℕ, (∀ j, block s (T+j) (n+1) ∈ A) ∧
      A.card ≤ h+(trimmed (wordEdge n) W h).card := by
  apply trimmed_cover mem
  intro j
  simpa [Nat.add_assoc] using word_step s (T+j) n

#print axioms word_step
#print axioms digit_factor_cover
end MinkowskiSeparation.ContactLanguage

