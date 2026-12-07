import LinearChartForms
import Form29753x13
namespace Cofactor29753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1516645192) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29753^2) : False := by
  apply PowerfulCofactorCharts.exclude 29753 1516645192 173 [(-29415,4472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29753Form13.verified
end Cofactor29753
