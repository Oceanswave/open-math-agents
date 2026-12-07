import LinearChartForms
import Form27689x100
namespace Cofactor27689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1591107978) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27689^2) : False := by
  apply PowerfulCofactorCharts.exclude 27689 1591107978 167 [(-7689,26600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27689Form100.verified
end Cofactor27689
