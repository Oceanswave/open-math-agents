import LinearChartForms
import Form29881x100
namespace Cofactor29881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1512310901) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29881^2) : False := by
  apply PowerfulCofactorCharts.exclude 29881 1512310901 173 [(-9881,28200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29881Form100.verified
end Cofactor29881
