import LinearChartForms
import Form14473x28
import Form14473x53
namespace Cofactor14473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2452065835) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14473^2) : False := by
  apply PowerfulCofactorCharts.exclude 14473 2452065835 121 [(-12905,6552),(-8855,11448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor14473Form28.verified
  · exact Cofactor14473Form53.verified
end Cofactor14473
