import LinearChartForms
import Form21929x5
namespace Cofactor21929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1858768408) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21929^2) : False := by
  apply PowerfulCofactorCharts.exclude 21929 1858768408 149 [(-21879,1480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21929Form5.verified
end Cofactor21929
