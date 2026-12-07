import LinearChartForms
import Form39937x39
namespace Cofactor39937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1246390726) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39937^2) : False := by
  apply PowerfulCofactorCharts.exclude 39937 1246390726 200 [(-36895,15288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39937Form39.verified
end Cofactor39937
