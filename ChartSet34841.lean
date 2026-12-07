import LinearChartForms
import Form34841x104
namespace Cofactor34841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1365140737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34841^2) : False := by
  apply PowerfulCofactorCharts.exclude 34841 1365140737 187 [(-13209,32240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34841Form104.verified
end Cofactor34841
