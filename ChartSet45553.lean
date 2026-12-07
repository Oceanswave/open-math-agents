import LinearChartForms
import Form45553x52
namespace Cofactor45553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1141720621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45553^2) : False := by
  apply PowerfulCofactorCharts.exclude 45553 1141720621 214 [(-40145,21528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45553Form52.verified
end Cofactor45553
