import LinearChartForms
import Form27409x105
namespace Cofactor27409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1601925718) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27409^2) : False := by
  apply PowerfulCofactorCharts.exclude 27409 1601925718 166 [(-5359,26880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27409Form105.verified
end Cofactor27409
