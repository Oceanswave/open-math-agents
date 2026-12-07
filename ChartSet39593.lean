import LinearChartForms
import Form39593x28
import Form39593x133
namespace Cofactor39593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1253599743) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39593^2) : False := by
  apply PowerfulCofactorCharts.exclude 39593 1253599743 199 [(-38025,11032),(-4215,39368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39593Form28.verified
  · exact Cofactor39593Form133.verified
end Cofactor39593
