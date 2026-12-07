import LinearChartForms
import Form31513x123
namespace Cofactor31513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1459636342) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31513^2) : False := by
  apply PowerfulCofactorCharts.exclude 31513 1459636342 178 [(-1255,31488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31513Form123.verified
end Cofactor31513
