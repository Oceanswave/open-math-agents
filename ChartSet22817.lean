import LinearChartForms
import Form22817x4
namespace Cofactor22817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1810223253) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22817^2) : False := by
  apply PowerfulCofactorCharts.exclude 22817 1810223253 152 [(-22785,1208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22817Form4.verified
end Cofactor22817
