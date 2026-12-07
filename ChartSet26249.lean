import LinearChartForms
import Form26249x40
namespace Cofactor26249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1648779804) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26249^2) : False := by
  apply PowerfulCofactorCharts.exclude 26249 1648779804 163 [(-23049,12560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26249Form40.verified
end Cofactor26249
