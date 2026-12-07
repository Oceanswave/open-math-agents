import LinearChartForms
import Form34129x105
namespace Cofactor34129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1384061725) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34129^2) : False := by
  apply PowerfulCofactorCharts.exclude 34129 1384061725 185 [(-12079,31920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34129Form105.verified
end Cofactor34129
