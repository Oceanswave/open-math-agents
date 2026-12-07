import LinearChartForms
import Form45737x109
namespace Cofactor45737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1138656469) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45737^2) : False := by
  apply PowerfulCofactorCharts.exclude 45737 1138656469 214 [(-21975,40112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45737Form109.verified
end Cofactor45737
