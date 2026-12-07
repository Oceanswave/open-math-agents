import LinearChartForms
import Form35753x28
namespace Cofactor35753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1341825914) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35753^2) : False := by
  apply PowerfulCofactorCharts.exclude 35753 1341825914 190 [(-34185,10472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35753Form28.verified
end Cofactor35753
