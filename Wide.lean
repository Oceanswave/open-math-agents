import Mathlib

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

theorem largeCheck : (widePow 112470414-1)%1009 = 308 := by decide +kernel

end PrimeFourthWide
