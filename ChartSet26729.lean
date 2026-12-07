import LinearChartForms
import Form26729x52
namespace Cofactor26729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1628981031) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26729^2) : False := by
  apply PowerfulCofactorCharts.exclude 26729 1628981031 164 [(-21321,16120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26729Form52.verified
end Cofactor26729
