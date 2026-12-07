import LinearChartForms
import Form31337x19
namespace Cofactor31337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1465096472) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31337^2) : False := by
  apply PowerfulCofactorCharts.exclude 31337 1465096472 178 [(-30615,6688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31337Form19.verified
end Cofactor31337
