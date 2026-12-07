import LinearChartForms
import Form14249x32
namespace Cofactor14249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2477697276) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14249^2) : False := by
  apply PowerfulCofactorCharts.exclude 14249 2477697276 120 [(-12201,7360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14249Form32.verified
end Cofactor14249
