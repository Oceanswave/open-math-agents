import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows21Group0

def entries:List (ℕ×ℕ):=[(0,213561),(1,245048),(11,116550),(12,124943),(13,140142),(14,160508),(15,184240),(16,209858)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 2097152 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows21Group0
