import LinearChartForms
import Form31489x60
namespace Cofactor31489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1460377910) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31489^2) : False := by
  apply PowerfulCofactorCharts.exclude 31489 1460377910 178 [(-24289,20040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31489Form60.verified
end Cofactor31489
