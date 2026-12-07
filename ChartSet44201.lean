import LinearChartForms
import Form44201x115
namespace Cofactor44201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1164885138) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44201^2) : False := by
  apply PowerfulCofactorCharts.exclude 44201 1164885138 211 [(-17751,40480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44201Form115.verified
end Cofactor44201
