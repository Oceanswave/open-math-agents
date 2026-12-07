import LinearChartForms
import Form15377x1
namespace Cofactor15377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2354995553) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15377^2) : False := by
  apply PowerfulCofactorCharts.exclude 15377 2354995553 125 [(-15375,248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15377Form1.verified
end Cofactor15377
