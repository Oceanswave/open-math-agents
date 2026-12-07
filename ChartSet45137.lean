import LinearChartForms
import Form45137x119
namespace Cofactor45137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1148724915) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45137^2) : False := by
  apply PowerfulCofactorCharts.exclude 45137 1148724915 213 [(-16815,41888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45137Form119.verified
end Cofactor45137
