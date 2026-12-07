import LinearChartForms
import Form20593x12
namespace Cofactor20593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1938316776) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20593^2) : False := by
  apply PowerfulCofactorCharts.exclude 20593 1938316776 144 [(-20305,3432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20593Form12.verified
end Cofactor20593
