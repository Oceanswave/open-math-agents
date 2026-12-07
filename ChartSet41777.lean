import LinearChartForms
import Form41777x89
namespace Cofactor41777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1209519852) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41777^2) : False := by
  apply PowerfulCofactorCharts.exclude 41777 1209519852 205 [(-25935,32752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41777Form89.verified
end Cofactor41777
