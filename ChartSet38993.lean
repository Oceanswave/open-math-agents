import LinearChartForms
import Form38993x97
namespace Cofactor38993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1266426728) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38993^2) : False := by
  apply PowerfulCofactorCharts.exclude 38993 1266426728 198 [(-20175,33368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38993Form97.verified
end Cofactor38993
