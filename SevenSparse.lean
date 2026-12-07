import SevenNumbers
namespace PrimeFourthCover.Eight
open Finset PrimeFourthWindows PrimeFourthWindows.Gaps PrimeFourthWindows.SplitCount PrimeFourthBand PrimeFourthRows PrimeFourthChunks FullCountInput
private theorem reach_of_whole {q k : ℕ} (limit : q≤340250525752/240) (yes : (whole weights k).testBit q=true) : Reach k q := by
  apply (row_spec _ _ (sort_nodup _ _) _ _ limit).mp
  change (rows (340250525752/240) primes k).testBit q=true
  rwa [row_reverse _ _ _ limit,rows_whole _ _ _ _ limit]

theorem clipped_reach (K guard b k : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (compat : compatible K base 1 ds ss=true) (safe : validChain [(guard,0)] ss=true)
    (fits : k≤K ∧ k<(terminal [(guard,0)] ss).length ∧ b≤base k+(slot (terminal [(guard,0)] ss) k).1)
    (q : ℕ) (qb : q<b) (cap : q≤340250525752/240)
    (bit : (field (fastRow ss) k <<< base k).testBit q=true) : Reach k q := by
  have rel := shifted_bit K base at0 ds ss compat guard safe (k:=k) (q:=q) (b:=b) (h:=0) fits.1 fits.2.1 (by simpa using fits.2.2) qb
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at rel
  rw [fastRow_eq,←rel,←same] at bit
  exact reach_of_whole cap bit

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem seven_sound {q : ℕ} (lo : 160000000≤q) (hi : q<395077635)
    (hole : markedGap gaps off (q-160000000)=false) : Reach 7 q :=
  clipped_reach 7 395072441 395077635 7 R152.base (by decide) inputs same Rare7.steps Rare7.aligned Rare7.safe
    (by decide +kernel) q hi (by omega) (complementary gap_valid sparse_check lo (by omega) hole)
end PrimeFourthCover.Eight
