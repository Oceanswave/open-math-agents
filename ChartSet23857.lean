import LinearChartForms
import Form23857x96
namespace Cofactor23857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1757224625) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23857^2) : False := by
  apply PowerfulCofactorCharts.exclude 23857 1757224625 155 [(-5425,23232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23857Form96.verified
end Cofactor23857
