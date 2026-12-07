import LinearChartForms
import Form39049x32
import Form39049x120
namespace Cofactor39049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1265215654) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39049^2) : False := by
  apply PowerfulCofactorCharts.exclude 39049 1265215654 198 [(-37001,12480),(-10249,37680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39049Form32.verified
  · exact Cofactor39049Form120.verified
end Cofactor39049
