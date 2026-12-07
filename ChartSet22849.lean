import LinearChartForms
import Form22849x57
import Form22849x68
namespace Cofactor22849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1808532715) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22849^2) : False := by
  apply PowerfulCofactorCharts.exclude 22849 1808532715 152 [(-16351,15960),(-13601,18360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor22849Form57.verified
  · exact Cofactor22849Form68.verified
end Cofactor22849
