import LinearChartForms
import Form44449x40
namespace Cofactor44449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1160548170) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44449^2) : False := by
  apply PowerfulCofactorCharts.exclude 44449 1160548170 211 [(-41249,16560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44449Form40.verified
end Cofactor44449
