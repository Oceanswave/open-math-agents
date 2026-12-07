import LinearChartForms
import Form29993x8
import Form29993x83
namespace Cofactor29993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1508543702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29993^2) : False := by
  apply PowerfulCofactorCharts.exclude 29993 1508543702 174 [(-29865,2768),(-16215,25232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29993Form8.verified
  · exact Cofactor29993Form83.verified
end Cofactor29993
