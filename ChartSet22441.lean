import LinearChartForms
import Form22441x96
namespace Cofactor22441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1830387455) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22441^2) : False := by
  apply PowerfulCofactorCharts.exclude 22441 1830387455 150 [(-4009,22080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22441Form96.verified
end Cofactor22441
