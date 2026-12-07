import LinearChartForms
import Form20369x40
namespace Cofactor20369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1952501437) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20369^2) : False := by
  apply PowerfulCofactorCharts.exclude 20369 1952501437 143 [(-17169,10960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20369Form40.verified
end Cofactor20369
