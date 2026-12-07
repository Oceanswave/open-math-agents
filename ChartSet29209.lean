import LinearChartForms
import Form29209x72
namespace Cofactor29209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1535418286) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29209^2) : False := by
  apply PowerfulCofactorCharts.exclude 29209 1535418286 171 [(-18841,22320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29209Form72.verified
end Cofactor29209
