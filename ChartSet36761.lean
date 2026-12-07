import LinearChartForms
import Form36761x131
namespace Cofactor36761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1317183524) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36761^2) : False := by
  apply PowerfulCofactorCharts.exclude 36761 1317183524 192 [(-2439,36680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36761Form131.verified
end Cofactor36761
