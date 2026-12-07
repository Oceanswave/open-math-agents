import LinearChartForms
import Form36329x80
import Form36329x115
namespace Cofactor36329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1327604977) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36329^2) : False := by
  apply PowerfulCofactorCharts.exclude 36329 1327604977 191 [(-23529,27680),(-9879,34960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36329Form80.verified
  · exact Cofactor36329Form115.verified
end Cofactor36329
