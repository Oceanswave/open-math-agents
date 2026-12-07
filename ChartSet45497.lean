import LinearChartForms
import Form45497x116
namespace Cofactor45497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1142657287) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45497^2) : False := by
  apply PowerfulCofactorCharts.exclude 45497 1142657287 214 [(-18585,41528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45497Form116.verified
end Cofactor45497
