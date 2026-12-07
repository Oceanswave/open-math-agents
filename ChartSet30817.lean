import LinearChartForms
import Form30817x111
namespace Cofactor30817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1481531633) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30817^2) : False := by
  apply PowerfulCofactorCharts.exclude 30817 1481531633 176 [(-6175,30192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30817Form111.verified
end Cofactor30817
