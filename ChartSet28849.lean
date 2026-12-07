import LinearChartForms
import Form28849x25
import Form28849x57
namespace Cofactor28849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1548165286) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28849^2) : False := by
  apply PowerfulCofactorCharts.exclude 28849 1548165286 170 [(-27599,8400),(-22351,18240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor28849Form25.verified
  · exact Cofactor28849Form57.verified
end Cofactor28849
