import LinearChartForms
import Form44809x60
namespace Cofactor44809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1154323843) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44809^2) : False := by
  apply PowerfulCofactorCharts.exclude 44809 1154323843 212 [(-37609,24360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44809Form60.verified
end Cofactor44809
