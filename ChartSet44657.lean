import LinearChartForms
import Form44657x79
namespace Cofactor44657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1156941691) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44657^2) : False := by
  apply PowerfulCofactorCharts.exclude 44657 1156941691 212 [(-32175,30968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44657Form79.verified
end Cofactor44657
