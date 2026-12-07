import LinearChartForms
import Form42001x40
import Form42001x105
namespace Cofactor42001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1205215608) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42001^2) : False := by
  apply PowerfulCofactorCharts.exclude 42001 1205215608 205 [(-38801,16080),(-19951,36960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42001Form40.verified
  · exact Cofactor42001Form105.verified
end Cofactor42001
