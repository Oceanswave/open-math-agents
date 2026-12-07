import LinearChartForms
import Form37441x71
namespace Cofactor37441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1301186477) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37441^2) : False := by
  apply PowerfulCofactorCharts.exclude 37441 1301186477 194 [(-27359,25560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37441Form71.verified
end Cofactor37441
