import LinearChartForms
import Form21017x101
namespace Cofactor21017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1912159072) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21017^2) : False := by
  apply PowerfulCofactorCharts.exclude 21017 1912159072 145 [(-615,21008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21017Form101.verified
end Cofactor21017
