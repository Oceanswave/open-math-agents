import LinearChartForms
import Form19009x28
namespace Cofactor19009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2044552753) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19009^2) : False := by
  apply PowerfulCofactorCharts.exclude 19009 2044552753 138 [(-17441,7560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19009Form28.verified
end Cofactor19009
