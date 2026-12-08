import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows21Group2

def entries:List (ℕ×ℕ):=[(94,188885),(95,213561),(96,245047),(108,153285),(109,168371),(110,188885),(111,213561),(112,245047)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 2097152 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows21Group2
