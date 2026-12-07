import LinearChartForms
import Form18769x88
namespace Cofactor18769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2061945006) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18769^2) : False := by
  apply PowerfulCofactorCharts.exclude 18769 2061945006 138 [(-3281,18480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18769Form88.verified
end Cofactor18769
