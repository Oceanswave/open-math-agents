import LinearChartForms
import Form19441x71
namespace Cofactor19441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2014151346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19441^2) : False := by
  apply PowerfulCofactorCharts.exclude 19441 2014151346 140 [(-9359,17040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19441Form71.verified
end Cofactor19441
