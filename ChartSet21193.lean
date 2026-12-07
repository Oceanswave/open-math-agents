import LinearChartForms
import Form21193x93
namespace Cofactor21193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1901557850) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21193^2) : False := by
  apply PowerfulCofactorCharts.exclude 21193 1901557850 146 [(-3895,20832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21193Form93.verified
end Cofactor21193
