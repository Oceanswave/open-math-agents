import LinearChartForms
import Form21737x91
namespace Cofactor21737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1869697859) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21737^2) : False := by
  apply PowerfulCofactorCharts.exclude 21737 1869697859 148 [(-5175,21112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21737Form91.verified
end Cofactor21737
