import LinearChartForms
import Form39313x63
namespace Cofactor39313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1259545063) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39313^2) : False := by
  apply PowerfulCofactorCharts.exclude 39313 1259545063 199 [(-31375,23688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39313Form63.verified
end Cofactor39313
