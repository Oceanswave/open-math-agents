import LinearChartForms
import Form26209x72
namespace Cofactor26209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1650456949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26209^2) : False := by
  apply PowerfulCofactorCharts.exclude 26209 1650456949 162 [(-15841,20880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26209Form72.verified
end Cofactor26209
