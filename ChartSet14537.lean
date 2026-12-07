import LinearChartForms
import Form14537x61
namespace Cofactor14537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2444863634) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14537^2) : False := by
  apply PowerfulCofactorCharts.exclude 14537 2444863634 121 [(-7095,12688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14537Form61.verified
end Cofactor14537
