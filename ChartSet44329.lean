import LinearChartForms
import Form44329x48
import Form44329x120
namespace Cofactor44329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1162641653) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44329^2) : False := by
  apply PowerfulCofactorCharts.exclude 44329 1162641653 211 [(-39721,19680),(-15529,41520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44329Form48.verified
  · exact Cofactor44329Form120.verified
end Cofactor44329
