import LinearChartForms
import Form27457x104
namespace Cofactor27457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1600058195) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27457^2) : False := by
  apply PowerfulCofactorCharts.exclude 27457 1600058195 166 [(-5825,26832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27457Form104.verified
end Cofactor27457
