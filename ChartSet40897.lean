import LinearChartForms
import Form40897x36
namespace Cofactor40897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1226808755) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40897^2) : False := by
  apply PowerfulCofactorCharts.exclude 40897 1226808755 203 [(-38305,14328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40897Form36.verified
end Cofactor40897
