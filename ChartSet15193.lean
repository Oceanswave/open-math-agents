import LinearChartForms
import Form15193x8
namespace Cofactor15193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2373971363) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15193^2) : False := by
  apply PowerfulCofactorCharts.exclude 15193 2373971363 124 [(-15065,1968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15193Form8.verified
end Cofactor15193
