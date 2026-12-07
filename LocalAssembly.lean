import NetworkCount
import SegmentRead
namespace PrimeFourthUniversal.Cross.Split87
open Net PrimeFourthWindows PrimeFourthWide PrimeFourthWindows.SplitCount
def predicted : List ℕ := [6626818,6655156,6682928,6675041,6628461,6646449,6666680,6648610,6613487,6597485,6629343,6665725,6663529]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
def tail_of_words (a b : ℕ→ℕ)
    (lc : ∀ t<13,Segment.Describes 6 13 1330644130 1417710524 ((1330644130+t)%13) (a t))
    (hc : ∀ t<13,Segment.Describes 71 13 1330644130 1417710524 ((1330644130+t)%13) (b t))
    (vals : ∀ t<13,ones (Project.width 13 87066394 t) (unionWord (a t) (b t))=predicted[t]?.getD 0) :
    {n : ℕ // ones 87066394 (Top.bothAt 6 71 1417710524 1330644130 87066394)=n} := ⟨86399712,by
  have el : certified 6 1417710524 := by decide +kernel
  have eh : certified 71 1417710524 := by decide +kernel
  have bl : Compact.base 6≤1330644130 := by decide +kernel
  have bh : Compact.base 71≤1330644130 := by decide +kernel
  have fits : Top.bothAt 6 71 1417710524 1330644130 87066394 < 2^87066394 := cap_fit _ _
  rw [sum_projections (M:=13) (word:=fun t=>unionWord (a t) (b t)) (by decide) (by decide) fits]
  · calc
      _ = ∑ t∈Finset.range 13,predicted[t]?.getD 0 := Finset.sum_congr rfl (fun t ht=>vals t (Finset.mem_range.mp ht))
      _ = _ := by decide +kernel
  · intro t ht
    have len : Project.width 13 1417710524 ((1330644130+t)%13)-Project.width 13 1330644130 ((1330644130+t)%13)=Project.width 13 87066394 t := by
      interval_cases t <;> decide
    constructor
    · rw [unionWord_eq,←len]
      exact Nat.or_lt_two_pow (Segment.fits (lc t ht)) (Segment.fits (hc t ht))
    · interval_cases t <;> decide
  · intro t ht i fit
    exact Segment.compare_bits (by decide) (by decide) (by decide) ht (lc t ht) (hc t ht) el eh bl bh (by decide) fit
  ⟩
end PrimeFourthUniversal.Cross.Split87
