import LinearChartForms
import Form26441x29
import Form26441x104
namespace Cofactor26441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1640788425) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26441^2) : False := by
  apply PowerfulCofactorCharts.exclude 26441 1640788425 163 [(-24759,9280),(-4809,26000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor26441Form29.verified
  · exact Cofactor26441Form104.verified
end Cofactor26441
