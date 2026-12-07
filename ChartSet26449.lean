import LinearChartForms
import Form26449x95
namespace Cofactor26449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1640457550) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26449^2) : False := by
  apply PowerfulCofactorCharts.exclude 26449 1640457550 163 [(-8399,25080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26449Form95.verified
end Cofactor26449
