import LinearChartForms
import Form26681x115
namespace Cofactor26681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1630934172) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26681^2) : False := by
  apply PowerfulCofactorCharts.exclude 26681 1630934172 164 [(-231,26680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26681Form115.verified
end Cofactor26681
