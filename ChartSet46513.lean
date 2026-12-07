import LinearChartForms
import Form46513x57
import Form46513x152
namespace Cofactor46513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1125956468) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46513^2) : False := by
  apply PowerfulCofactorCharts.exclude 46513 1125956468 216 [(-40015,23712),(-305,46512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46513Form57.verified
  · exact Cofactor46513Form152.verified
end Cofactor46513
