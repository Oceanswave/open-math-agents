import LinearChartForms
import Form26017x41
namespace Cofactor26017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1658567011) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26017^2) : False := by
  apply PowerfulCofactorCharts.exclude 26017 1658567011 162 [(-22655,12792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26017Form41.verified
end Cofactor26017
