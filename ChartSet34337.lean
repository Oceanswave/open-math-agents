import LinearChartForms
import Form34337x76
namespace Cofactor34337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1378466666) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34337^2) : False := by
  apply PowerfulCofactorCharts.exclude 34337 1378466666 186 [(-22785,25688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34337Form76.verified
end Cofactor34337
