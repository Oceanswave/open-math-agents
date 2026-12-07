import LinearChartForms
import Form14753x47
namespace Cofactor14753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2420941375) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14753^2) : False := by
  apply PowerfulCofactorCharts.exclude 14753 2420941375 122 [(-10335,10528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14753Form47.verified
end Cofactor14753
