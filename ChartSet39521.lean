import LinearChartForms
import Form39521x136
namespace Cofactor39521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1255121833) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39521^2) : False := by
  apply PowerfulCofactorCharts.exclude 39521 1255121833 199 [(-2529,39440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39521Form136.verified
end Cofactor39521
