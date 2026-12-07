import LinearChartForms
import Form46217x116
import Form46217x139
namespace Cofactor46217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1130758862) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46217^2) : False := by
  apply PowerfulCofactorCharts.exclude 46217 1130758862 215 [(-19305,41992),(-7575,45592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46217Form116.verified
  · exact Cofactor46217Form139.verified
end Cofactor46217
