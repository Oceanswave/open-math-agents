import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows23Group1

def entries:List (ℕ×ℕ):=[(36,593836),(37,709041),(38,832794),(39,984280),(101,591796),(102,692147),(103,726464),(104,538876)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 8388608 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows23Group1
