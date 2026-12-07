import LinearChartForms
import Form44969x5
import Form44969x100
namespace Cofactor44969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1151584156) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44969^2) : False := by
  apply PowerfulCofactorCharts.exclude 44969 1151584156 213 [(-44919,2120),(-24969,37400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44969Form5.verified
  · exact Cofactor44969Form100.verified
end Cofactor44969
