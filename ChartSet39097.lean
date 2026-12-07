import LinearChartForms
import Form39097x84
namespace Cofactor39097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264179892) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39097^2) : False := by
  apply PowerfulCofactorCharts.exclude 39097 1264179892 198 [(-24985,30072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39097Form84.verified
end Cofactor39097
