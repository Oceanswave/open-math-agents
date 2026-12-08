import PackedRunTable
import EqualRunFixed
import EqualRunDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open OMA.S_oeis_a048820 Set Filter
open scoped Topology
def checked : RunCertificate where
  potential:=Packed.potential
  max_potential:=fun _ hj=>of_decide_eq_true (List.all_eq_true.mp Packed.max_potential _ (List.mem_range.mpr hj))
  dual:=fun _ hj=>Packed.finite_dual hj

theorem equal_runs_obstruction {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ C:ℕ,∀ n:ℕ,210*n≤553*constantWindows x n+C:=
  runs_between checked hf ha hb ab fa fb

theorem five_of_equal_runs (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → unboundedRunDeficit x):type_of% @OMA.S_oeis_a048820.main:=
  five_of_run_deficit checked each

theorem five_of_three_eighths (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → Tendsto (fun n:ℕ=>(constantWindows x n:ℝ)/n) atTop (𝓝 (3/8:ℝ))):
    type_of% @OMA.S_oeis_a048820.main:=five_of_equal_runs (fun f hf x hx fx=>fair_run_deficit (each f hf x hx fx))

#print axioms Packed.max_potential
#print axioms Packed.finite_dual
#print axioms run_step
#print axioms run_balance
#print axioms total_identity
#print axioms constant_lower
#print axioms equal_digit_count
#print axioms equal_runs_obstruction
#print axioms fair_run_deficit
#print axioms five_of_equal_runs
#print axioms five_of_three_eighths
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency

