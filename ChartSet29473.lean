import LinearChartForms
import Form29473x87
namespace Cofactor29473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1526235690) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29473^2) : False := by
  apply PowerfulCofactorCharts.exclude 29473 1526235690 172 [(-14335,25752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29473Form87.verified
end Cofactor29473
