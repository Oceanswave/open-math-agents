import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows22Group1

def entries:List (ℕ×ℕ):=[(21,471688),(26,146443),(32,285517),(33,335654),(34,400136),(35,485669),(91,146443),(97,285517)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 4194304 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows22Group1
