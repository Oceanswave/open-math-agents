import RunRows21Group0
import RunRows21Group1
import RunRows21Group2
import RunRows21Group3
import RunRows21Group4
import RunRows22Group0
import RunRows22Group1
import RunRows22Group2
import RunRows22Group3
import RunRows22Group4
import RunRows23Group0
import RunRows23Group1
import RunRows23Group2
import RunRows23Group3
import RunRows24Group0
import RunRows24Group1
import RunRows24Group2
namespace FourthKernel.RunStatistics
open FourthKernel.ResidueCensus Finset
def certifiedEntries:List (ℕ×ℕ):=RunRows21Group0.entries ++ (RunRows21Group1.entries ++ (RunRows21Group2.entries ++ (RunRows21Group3.entries ++ (RunRows21Group4.entries ++ (RunRows22Group0.entries ++ (RunRows22Group1.entries ++ (RunRows22Group2.entries ++ (RunRows22Group3.entries ++ (RunRows22Group4.entries ++ (RunRows23Group0.entries ++ (RunRows23Group1.entries ++ (RunRows23Group2.entries ++ (RunRows23Group3.entries ++ (RunRows24Group0.entries ++ (RunRows24Group1.entries ++ (RunRows24Group2.entries))))))))))))))))
theorem certified_exact (e:ℕ×ℕ) (h:e∈certifiedEntries):(classStarts e.1).card=e.2:=by
  simp only [certifiedEntries,List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact RunRows21Group0.exact_rows e h
  · exact RunRows21Group1.exact_rows e h
  · exact RunRows21Group2.exact_rows e h
  · exact RunRows21Group3.exact_rows e h
  · exact RunRows21Group4.exact_rows e h
  · exact RunRows22Group0.exact_rows e h
  · exact RunRows22Group1.exact_rows e h
  · exact RunRows22Group2.exact_rows e h
  · exact RunRows22Group3.exact_rows e h
  · exact RunRows22Group4.exact_rows e h
  · exact RunRows23Group0.exact_rows e h
  · exact RunRows23Group1.exact_rows e h
  · exact RunRows23Group2.exact_rows e h
  · exact RunRows23Group3.exact_rows e h
  · exact RunRows24Group0.exact_rows e h
  · exact RunRows24Group1.exact_rows e h
  · exact RunRows24Group2.exact_rows e h
def estimates:Array ℕ:=#[213561,245048,285516,335560,399084,476396,531429,437236,219757,132739,116515,116550,124943,140142,160508,184240,209858,241031,281369,330987,393984,471688,530335,451209,248810,160239,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2159610,2457915,2783678,3147749,3551945,4013532,4535361,5127651,5775262,6461653,7197780,7984114,8832361,9742448,10718491,11770050,12891166,14079274,15347216,16725687,18229766,19880393,21703145,23705232,25870668,28233378,30759826,33464068,36347310,39414794,42629194,45996637,49547412,53273786,57173280,61298158,65628729,70180272,74974422,79747343,78322021,0,0,0,0,160242,146443,153285,168371,188885,213561,245047,285517,335654,400115,485455,591796,692147,726464,538876,251496,160242,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2159610,2457915,2783678,3147749,3551945,4013532,4535361,5127651,5775262,6461653,7197780,7984114,8832361,9742448,10718491,11770050,12891166,14079274,15347216,16725686,18229681,19876923,21610672,21871744,0,0,0,0,160242,146443,153285,168371,188885,213561,245047,285517,335654,400115,485455,591796,692147,726464,538876,251496,160242,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2159610,2457915,2783678,3147749,3551945,4013532,4535361,5127651,5775262,6461653,7197780,7984114,8832361,9742448,10718491,11770050,12891166,14079274,15347216,16725687,18229766,19880393,21703145,23705232,25870668,28233378,30759826,33464068,36347310,39414794,42629194,45996637,49547412,53273786,57173280,61298158,65628729,70180272,74974422,79747343,78322021,0,0,0,0,160242,146443,153285,168371,188885]
set_option maxRecDepth 16000 in
private theorem coverage:(List.range 240).all (fun r=>decide ((r,estimates[r]!)∈certifiedEntries ∨ estimates[r]! = (totals[r]!-totals[(r+239)%240]!)))=true:=by decide +kernel

theorem estimate_lower {r:ℕ} (fit:r<240):estimates[r]!≤(classStarts r).card:=by
  rcases of_decide_eq_true (List.all_eq_true.mp coverage r (List.mem_range.mpr fit)) with exact_|rise
  · exact (certified_exact (r,estimates[r]!) exact_).ge
  · rw [rise];exact class_rise_le_starts fit
theorem certified_class_count:certifiedEntries.length=122:=by decide
theorem certified_subtotal:(certifiedEntries.map Prod.snd).sum=60263957:=by decide +kernel
theorem certified_run_lower:2520521473 ≤ startValues.card:=by
  rw [starts_partition]
  have sum_:(∑r∈range 240,estimates[r]!)=2520521473:=by decide +kernel
  rw [←sum_]
  exact sum_le_sum fun _ h=>estimate_lower (mem_range.mp h)
#print axioms certified_exact
#print axioms certified_subtotal
#print axioms certified_run_lower
end FourthKernel.RunStatistics
