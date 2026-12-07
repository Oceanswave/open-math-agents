import LinearChartForms
import Form25657x76
namespace Cofactor25657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1674045476) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25657^2) : False := by
  apply PowerfulCofactorCharts.exclude 25657 1674045476 161 [(-14105,21432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25657Form76.verified
end Cofactor25657
