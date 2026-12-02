import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib

-- Credit: @Oceanswave

/-!
Every finite simple graph with minimum degree at least `3` and diameter at most `2` contains a
cycle of length `4` or `8` (and hence of length `2^k` for some `k ≥ 2`). This follows directly
from `OMA.R_Erdos64_erdos_64_R3_H1_R3.short_walks`.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3.H1 := by
  exact OMA.R_Erdos64_erdos_64_R3_H1_R3.short_walks
