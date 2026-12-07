import LinearChartForms
import Form15017x56
namespace Cofactor15017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2392484028) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15017^2) : False := by
  apply PowerfulCofactorCharts.exclude 15017 2392484028 123 [(-8745,12208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15017Form56.verified
end Cofactor15017
