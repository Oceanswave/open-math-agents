import LinearChartForms
import Form37337x59
namespace Cofactor37337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1303601609) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37337^2) : False := by
  apply PowerfulCofactorCharts.exclude 37337 1303601609 194 [(-30375,21712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37337Form59.verified
end Cofactor37337
