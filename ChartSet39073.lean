import LinearChartForms
import Form39073x47
import Form39073x88
namespace Cofactor39073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264697508) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39073^2) : False := by
  apply PowerfulCofactorCharts.exclude 39073 1264697508 198 [(-34655,18048),(-23585,31152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39073Form47.verified
  · exact Cofactor39073Form88.verified
end Cofactor39073
