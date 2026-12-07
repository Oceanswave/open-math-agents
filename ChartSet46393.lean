import LinearChartForms
import Form46393x32
import Form46393x72
namespace Cofactor46393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1127897229) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46393^2) : False := by
  apply PowerfulCofactorCharts.exclude 46393 1127897229 216 [(-44345,13632),(-36025,29232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46393Form32.verified
  · exact Cofactor46393Form72.verified
end Cofactor46393
