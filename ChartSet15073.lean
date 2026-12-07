import LinearChartForms
import Form15073x48
namespace Cofactor15073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2386554565) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15073^2) : False := by
  apply PowerfulCofactorCharts.exclude 15073 2386554565 123 [(-10465,10848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15073Form48.verified
end Cofactor15073
