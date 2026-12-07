import LinearChartForms
import Form33881x5
import Form33881x91
namespace Cofactor33881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1390807490) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33881^2) : False := by
  apply PowerfulCofactorCharts.exclude 33881 1390807490 185 [(-33831,1840),(-17319,29120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor33881Form5.verified
  · exact Cofactor33881Form91.verified
end Cofactor33881
