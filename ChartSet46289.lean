import LinearChartForms
import Form46289x8
import Form46289x55
namespace Cofactor46289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1129586002) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46289^2) : False := by
  apply PowerfulCofactorCharts.exclude 46289 1129586002 216 [(-46161,3440),(-40239,22880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46289Form8.verified
  · exact Cofactor46289Form55.verified
end Cofactor46289
