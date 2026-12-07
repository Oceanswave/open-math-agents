import LinearChartForms
import Form38537x11
import Form38537x76
namespace Cofactor38537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1276397365) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38537^2) : False := by
  apply PowerfulCofactorCharts.exclude 38537 1276397365 197 [(-38295,4312),(-26985,27512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38537Form11.verified
  · exact Cofactor38537Form76.verified
end Cofactor38537
