import LinearChartForms
import Form35377x39
import Form35377x121
namespace Cofactor35377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1351316770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35377^2) : False := by
  apply PowerfulCofactorCharts.exclude 35377 1351316770 189 [(-32335,14352),(-6095,34848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35377Form39.verified
  · exact Cofactor35377Form121.verified
end Cofactor35377
