import LinearChartForms
import Form40961x31
namespace Cofactor40961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1225530527) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40961^2) : False := by
  apply PowerfulCofactorCharts.exclude 40961 1225530527 203 [(-39039,12400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40961Form31.verified
end Cofactor40961
