import LinearChartForms
import Form28657x89
namespace Cofactor28657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1555072657) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28657^2) : False := by
  apply PowerfulCofactorCharts.exclude 28657 1555072657 170 [(-12815,25632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28657Form89.verified
end Cofactor28657
