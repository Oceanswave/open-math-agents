import LinearChartForms
import Form41081x85
namespace Cofactor41081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1223142800) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41081^2) : False := by
  apply PowerfulCofactorCharts.exclude 41081 1223142800 203 [(-26631,31280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41081Form85.verified
end Cofactor41081
