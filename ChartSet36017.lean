import LinearChartForms
import Form36017x71
namespace Cofactor36017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1335260936) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36017^2) : False := by
  apply PowerfulCofactorCharts.exclude 36017 1335260936 190 [(-25935,24992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36017Form71.verified
end Cofactor36017
