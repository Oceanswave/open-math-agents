import LinearChartForms
import Form34849x120
namespace Cofactor34849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1364931806) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34849^2) : False := by
  apply PowerfulCofactorCharts.exclude 34849 1364931806 187 [(-6049,34320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34849Form120.verified
end Cofactor34849
