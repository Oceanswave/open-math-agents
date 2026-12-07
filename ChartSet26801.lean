import LinearChartForms
import Form26801x76
namespace Cofactor26801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1626062254) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26801^2) : False := by
  apply PowerfulCofactorCharts.exclude 26801 1626062254 164 [(-15249,22040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26801Form76.verified
end Cofactor26801
