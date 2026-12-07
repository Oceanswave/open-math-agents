import LinearChartForms
import Form45433x8
namespace Cofactor45433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1143730118) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45433^2) : False := by
  apply PowerfulCofactorCharts.exclude 45433 1143730118 214 [(-45305,3408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45433Form8.verified
end Cofactor45433
