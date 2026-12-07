import LinearChartForms
import Form18457x36
namespace Cofactor18457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2085116986) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18457^2) : False := by
  apply PowerfulCofactorCharts.exclude 18457 2085116986 136 [(-15865,9432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18457Form36.verified
end Cofactor18457
