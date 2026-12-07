import LinearChartForms
import Form31601x25
namespace Cofactor31601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1456925295) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31601^2) : False := by
  apply PowerfulCofactorCharts.exclude 31601 1456925295 178 [(-30351,8800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31601Form25.verified
end Cofactor31601
