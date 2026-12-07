import LinearChartForms
import Form18433x48
namespace Cofactor18433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2086926493) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18433^2) : False := by
  apply PowerfulCofactorCharts.exclude 18433 2086926493 136 [(-13825,12192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18433Form48.verified
end Cofactor18433
