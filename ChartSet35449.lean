import LinearChartForms
import Form35449x85
namespace Cofactor35449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1349486389) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35449^2) : False := by
  apply PowerfulCofactorCharts.exclude 35449 1349486389 189 [(-20999,28560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35449Form85.verified
end Cofactor35449
