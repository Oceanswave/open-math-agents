import LinearChartForms
import Form34369x12
namespace Cofactor34369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1377610900) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34369^2) : False := by
  apply PowerfulCofactorCharts.exclude 34369 1377610900 186 [(-34081,4440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34369Form12.verified
end Cofactor34369
