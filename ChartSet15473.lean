import LinearChartForms
import Form15473x52
namespace Cofactor15473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2345244632) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15473^2) : False := by
  apply PowerfulCofactorCharts.exclude 15473 2345244632 125 [(-10065,11752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15473Form52.verified
end Cofactor15473
