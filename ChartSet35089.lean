import LinearChartForms
import Form35089x40
namespace Cofactor35089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1358700828) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35089^2) : False := by
  apply PowerfulCofactorCharts.exclude 35089 1358700828 188 [(-31889,14640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35089Form40.verified
end Cofactor35089
