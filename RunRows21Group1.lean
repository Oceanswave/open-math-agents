import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows21Group1

def entries:List (ℕ×ℕ):=[(17,241031),(27,153285),(28,168371),(29,188885),(30,213561),(31,245047),(92,153285),(93,168371)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 2097152 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows21Group1
