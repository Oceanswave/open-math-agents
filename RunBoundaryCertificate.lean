import RunBoundaryWords
namespace FourthKernel.RunStatistics
open FourthKernel.ResidueCensus PrimeFourthWide

def checkRunCount (b r starts:ℕ):Bool:=
  let a:=missingWord b r
  let s:=(r+239)%240
  let p:=missingWord b s
  decide (r<240 ∧ 240*b+239≤340250525752 ∧ ones b a=totals[r]! ∧ ones b p=totals[s]! ∧
    ones b (newStarts a (p <<< (if r=0 then 1 else 0)))=starts)

theorem checked_run_count {b r c:ℕ} (ok:checkRunCount b r c=true):(classStarts r).card=c:=by
  obtain ⟨fit,cap,a,p,n⟩:=of_decide_eq_true ok
  have s:(r+239)%240<240:=Nat.mod_lt _ (by decide)
  have W:=exception_mask fit (show 240*b+r≤340250525752 by omega) a
  have P:=exception_mask s (show 240*b+((r+239)%240)≤340250525752 by omega) p
  exact (row_starts_card fit (missing_below b r) (by omega) W P).trans n

#print axioms checked_run_count
end FourthKernel.RunStatistics

