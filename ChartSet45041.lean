import LinearChartForms
import Form45041x71
import Form45041x104
namespace Cofactor45041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1150356590) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45041^2) : False := by
  apply PowerfulCofactorCharts.exclude 45041 1150356590 213 [(-34959,28400),(-23409,38480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor45041Form71.verified
  · exact Cofactor45041Form104.verified
end Cofactor45041
