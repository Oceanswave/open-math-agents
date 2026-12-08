import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows22Group3

def entries:List (ℕ×ℕ):=[(155,146443),(161,285517),(162,335654),(163,400115),(164,485455),(171,146443),(177,285517),(178,335654)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 4194304 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows22Group3
