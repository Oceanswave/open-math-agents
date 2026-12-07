import LinearChartForms
import Form32657x41
import Form32657x64
namespace Cofactor32657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1425346029) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32657^2) : False := by
  apply PowerfulCofactorCharts.exclude 32657 1425346029 181 [(-29295,14432),(-24465,21632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor32657Form41.verified
  · exact Cofactor32657Form64.verified
end Cofactor32657
