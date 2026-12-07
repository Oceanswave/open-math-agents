import LinearChartForms
import Form44761x69
import Form44761x144
namespace Cofactor44761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1155148931) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44761^2) : False := by
  apply PowerfulCofactorCharts.exclude 44761 1155148931 212 [(-35239,27600),(-3289,44640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44761Form69.verified
  · exact Cofactor44761Form144.verified
end Cofactor44761
