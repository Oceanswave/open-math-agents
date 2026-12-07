import LinearChartForms
import Form22937x76
namespace Cofactor22937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1803904013) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22937^2) : False := by
  apply PowerfulCofactorCharts.exclude 22937 1803904013 152 [(-11385,19912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22937Form76.verified
end Cofactor22937
