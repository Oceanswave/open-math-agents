import LinearChartForms
import Form45289x45
namespace Cofactor45289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1146153223) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45289^2) : False := by
  apply PowerfulCofactorCharts.exclude 45289 1146153223 213 [(-41239,18720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45289Form45.verified
end Cofactor45289
