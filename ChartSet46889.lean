import LinearChartForms
import Form46889x83
namespace Cofactor46889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1119929077) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46889^2) : False := by
  apply PowerfulCofactorCharts.exclude 46889 1119929077 217 [(-33111,33200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46889Form83.verified
end Cofactor46889
