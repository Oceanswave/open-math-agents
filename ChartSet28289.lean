import LinearChartForms
import Form28289x20
namespace Cofactor28289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1568529787) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28289^2) : False := by
  apply PowerfulCofactorCharts.exclude 28289 1568529787 169 [(-27489,6680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28289Form20.verified
end Cofactor28289
