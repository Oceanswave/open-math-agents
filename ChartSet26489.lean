import LinearChartForms
import Form26489x83
namespace Cofactor26489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1638805673) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26489^2) : False := by
  apply PowerfulCofactorCharts.exclude 26489 1638805673 163 [(-12711,23240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26489Form83.verified
end Cofactor26489
