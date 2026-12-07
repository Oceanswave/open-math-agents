import LinearChartForms
import Form46441x120
namespace Cofactor46441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1127119921) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46441^2) : False := by
  apply PowerfulCofactorCharts.exclude 46441 1127119921 216 [(-17641,42960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46441Form120.verified
end Cofactor46441
