import LinearChartForms
import Form25849x107
namespace Cofactor25849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1665745582) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25849^2) : False := by
  apply PowerfulCofactorCharts.exclude 25849 1665745582 161 [(-2951,25680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25849Form107.verified
end Cofactor25849
