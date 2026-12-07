import LinearChartForms
import Form26953x48
namespace Cofactor26953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1619943099) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26953^2) : False := by
  apply PowerfulCofactorCharts.exclude 26953 1619943099 165 [(-22345,15072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26953Form48.verified
end Cofactor26953
