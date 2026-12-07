import LinearChartForms
import Form42937x144
namespace Cofactor42937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1187636044) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42937^2) : False := by
  apply PowerfulCofactorCharts.exclude 42937 1187636044 208 [(-1465,42912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42937Form144.verified
end Cofactor42937
