import LinearChartForms
import Form41521x39
namespace Cofactor41521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1214486331) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41521^2) : False := by
  apply PowerfulCofactorCharts.exclude 41521 1214486331 204 [(-38479,15600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41521Form39.verified
end Cofactor41521
