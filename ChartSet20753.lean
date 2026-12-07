import LinearChartForms
import Form20753x68
namespace Cofactor20753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1928341333) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20753^2) : False := by
  apply PowerfulCofactorCharts.exclude 20753 1928341333 145 [(-11505,17272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20753Form68.verified
end Cofactor20753
