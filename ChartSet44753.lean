import LinearChartForms
import Form44753x97
namespace Cofactor44753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1155286589) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44753^2) : False := by
  apply PowerfulCofactorCharts.exclude 44753 1155286589 212 [(-25935,36472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44753Form97.verified
end Cofactor44753
