import LinearChartForms
import Form32633x52
namespace Cofactor32633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1426044792) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32633^2) : False := by
  apply PowerfulCofactorCharts.exclude 32633 1426044792 181 [(-27225,17992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32633Form52.verified
end Cofactor32633
