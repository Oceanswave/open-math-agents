import LinearChartForms
import Form27449x43
namespace Cofactor27449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1600369071) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27449^2) : False := by
  apply PowerfulCofactorCharts.exclude 27449 1600369071 166 [(-23751,13760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27449Form43.verified
end Cofactor27449
