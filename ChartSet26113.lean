import LinearChartForms
import Form26113x52
namespace Cofactor26113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1654499557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26113^2) : False := by
  apply PowerfulCofactorCharts.exclude 26113 1654499557 162 [(-20705,15912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26113Form52.verified
end Cofactor26113
