import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows21Group3

def entries:List (ℕ×ℕ):=[(156,153285),(157,168371),(158,188885),(159,213561),(160,245047),(172,153285),(173,168371),(174,188885)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 2097152 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows21Group3
