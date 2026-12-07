import LinearChartForms
import Form35537x41
namespace Cofactor35537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1347257654) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35537^2) : False := by
  apply PowerfulCofactorCharts.exclude 35537 1347257654 189 [(-32175,15088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35537Form41.verified
end Cofactor35537
