import LinearChartForms
import Form21089x8
namespace Cofactor21089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1907804387) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21089^2) : False := by
  apply PowerfulCofactorCharts.exclude 21089 1907804387 146 [(-20961,2320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21089Form8.verified
end Cofactor21089
