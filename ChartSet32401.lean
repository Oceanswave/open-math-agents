import LinearChartForms
import Form32401x1
namespace Cofactor32401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1432843941) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32401^2) : False := by
  apply PowerfulCofactorCharts.exclude 32401 1432843941 181 [(-32399,360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32401Form1.verified
end Cofactor32401
