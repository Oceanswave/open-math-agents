import LinearChartForms
import Form31481x109
namespace Cofactor31481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1460625308) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31481^2) : False := by
  apply PowerfulCofactorCharts.exclude 31481 1460625308 178 [(-7719,30520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31481Form109.verified
end Cofactor31481
