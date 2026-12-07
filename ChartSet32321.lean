import LinearChartForms
import Form32321x80
namespace Cofactor32321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1435207322) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32321^2) : False := by
  apply PowerfulCofactorCharts.exclude 32321 1435207322 180 [(-19521,25760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32321Form80.verified
end Cofactor32321
