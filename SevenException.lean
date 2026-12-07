import SevenBands
namespace PrimeFourthCover.Seven
open PrimeFourthRows PrimeFourthBand Finset
theorem exceptional : Reach 7 864482594 := by
  refine ⟨([37, 353, 373, 397, 409, 479, 509]:List ℕ).toFinset,?_,?_,?_⟩
  · rw [primes_explicit];decide +kernel
  · decide +kernel
  · decide +kernel
end PrimeFourthCover.Seven
