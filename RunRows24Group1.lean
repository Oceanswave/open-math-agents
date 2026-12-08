import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows24Group1

def entries:List (ℕ×ℕ):=[(123,1530001),(124,1756332),(125,2003866),(154,160242),(185,1147140),(186,1327077),(187,1530001),(188,1756332)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 16777216 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows24Group1
