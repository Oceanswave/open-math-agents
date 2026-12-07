import LinearChartForms
import Form40681x91
import Form40681x116
namespace Cofactor40681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1231147500) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40681^2) : False := by
  apply PowerfulCofactorCharts.exclude 40681 1231147500 202 [(-24119,32760),(-13769,38280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor40681Form91.verified
  · exact Cofactor40681Form116.verified
end Cofactor40681
