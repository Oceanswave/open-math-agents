import RunBoundaryCertificate
namespace FourthKernel.RunStatistics.RunRows23Group3

def entries:List (ℕ×ℕ):=[(167,726464),(168,538876),(169,251496),(170,160242),(181,593836),(182,709041),(183,832794),(184,984280)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 400000000 in
theorem checked:entries.all (fun v=>checkRunCount 8388608 v.1 v.2)=true:=by decide +kernel

theorem exact_rows:∀e∈entries,(classStarts e.1).card=e.2:=fun e h=>checked_run_count (List.all_eq_true.mp checked e h)
#print axioms exact_rows
end FourthKernel.RunStatistics.RunRows23Group3
