import MixedRows
namespace PrimeFourthUniversal.Mixed
open PrimeFourthCover PrimeFourthWide
structure Item where
  r : ℕ
  k : ℕ
  h : ℕ
  start : ℕ
  missing : ℕ
  deriving DecidableEq
def itemCheck (b : ℕ) (e : Item) : Bool :=
  decide (0<b ∧ e.r<240 ∧ 240*b+e.r≤340250525752 ∧ (e.k,e.h)∈options e.r ∧ e.start+e.h≤b) &&
    decide (b-ones b (lowWord b e.r)=e.missing)
theorem item_sound (b : ℕ) (e : Item) (test : itemCheck b e=true)
    (above : ∀ q,e.start≤q → q≤1417710523 → Reach e.k q) : missed e.r=e.missing := by
  obtain ⟨conds,result⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨bp,small,limit,opt,low⟩ := of_decide_eq_true conds
  exact (counted bp small limit opt low above).trans (of_decide_eq_true result)
end PrimeFourthUniversal.Mixed
