import LinearChartForms
import Form22721x65
namespace Cofactor22721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1815318666) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22721^2) : False := by
  apply PowerfulCofactorCharts.exclude 22721 1815318666 151 [(-14271,17680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22721Form65.verified
end Cofactor22721
