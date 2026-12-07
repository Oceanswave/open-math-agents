import LinearChartForms
import Form20521x45
namespace Cofactor20521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1942847983) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20521^2) : False := by
  apply PowerfulCofactorCharts.exclude 20521 1942847983 144 [(-16471,12240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20521Form45.verified
end Cofactor20521
