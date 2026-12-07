import LinearChartForms
import Form13921x40
namespace Cofactor13921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2516464909) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13921^2) : False := by
  apply PowerfulCofactorCharts.exclude 13921 2516464909 118 [(-10721,8880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13921Form40.verified
end Cofactor13921
