import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows22Group0

def entries:List (ℕ×ℕ):=[(2,285516),(3,335560),(4,399084),(5,476396),(10,116515),(18,281369),(19,330987),(20,393984)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 4194304 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows22Group0
