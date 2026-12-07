import LinearChartForms
import Form24337x1
namespace Cofactor24337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1734042775) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24337^2) : False := by
  apply PowerfulCofactorCharts.exclude 24337 1734042775 157 [(-24335,312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24337Form1.verified
end Cofactor24337
