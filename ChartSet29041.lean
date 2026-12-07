import LinearChartForms
import Form29041x104
import Form29041x120
namespace Cofactor29041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1541334111) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29041^2) : False := by
  apply PowerfulCofactorCharts.exclude 29041 1541334111 171 [(-7409,28080),(-241,29040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29041Form104.verified
  · exact Cofactor29041Form120.verified
end Cofactor29041
