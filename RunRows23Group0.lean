import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows23Group0

def entries:List (ℕ×ℕ):=[(6,531429),(7,437236),(8,219757),(9,132739),(22,530335),(23,451209),(24,248810),(25,160239)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 8388608 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows23Group0
