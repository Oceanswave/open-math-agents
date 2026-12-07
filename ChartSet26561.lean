import LinearChartForms
import Form26561x31
namespace Cofactor26561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1635842748) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26561^2) : False := by
  apply PowerfulCofactorCharts.exclude 26561 1635842748 163 [(-24639,9920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26561Form31.verified
end Cofactor26561
