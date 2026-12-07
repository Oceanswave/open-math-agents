import LinearChartForms
import Form26833x97
namespace Cofactor26833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1624769210) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26833^2) : False := by
  apply PowerfulCofactorCharts.exclude 26833 1624769210 164 [(-8015,25608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26833Form97.verified
end Cofactor26833
