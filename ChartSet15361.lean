import LinearChartForms
import Form15361x31
namespace Cofactor15361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2356630577) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15361^2) : False := by
  apply PowerfulCofactorCharts.exclude 15361 2356630577 124 [(-13439,7440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15361Form31.verified
end Cofactor15361
