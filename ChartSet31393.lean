import LinearChartForms
import Form31393x8
namespace Cofactor31393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1463353625) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31393^2) : False := by
  apply PowerfulCofactorCharts.exclude 31393 1463353625 178 [(-31265,2832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31393Form8.verified
end Cofactor31393
