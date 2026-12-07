import LinearChartForms
import Form24977x104
namespace Cofactor24977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1704293228) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24977^2) : False := by
  apply PowerfulCofactorCharts.exclude 24977 1704293228 159 [(-3345,24752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24977Form104.verified
end Cofactor24977
