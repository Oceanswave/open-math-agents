import LinearChartForms
import Form36097x104
namespace Cofactor36097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1333287358) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36097^2) : False := by
  apply PowerfulCofactorCharts.exclude 36097 1333287358 190 [(-14465,33072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36097Form104.verified
end Cofactor36097
