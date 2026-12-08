import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows24Group0

def entries:List (ℕ×ℕ):=[(40,1147140),(41,1327077),(42,1530001),(43,1756332),(44,2003866),(90,160242),(121,1147140),(122,1327077)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 16777216 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows24Group0
