import LinearChartForms
import Form20201x100
namespace Cofactor20201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1963311702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20201^2) : False := by
  apply PowerfulCofactorCharts.exclude 20201 1963311702 143 [(-201,20200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20201Form100.verified
end Cofactor20201
