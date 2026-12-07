import LinearChartForms
import Form27529x75
namespace Cofactor27529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1597267091) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27529^2) : False := by
  apply PowerfulCofactorCharts.exclude 27529 1597267091 166 [(-16279,22200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27529Form75.verified
end Cofactor27529
