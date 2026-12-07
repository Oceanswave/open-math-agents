import LinearChartForms
import Form43289x5
import Form43289x133
namespace Cofactor43289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1181189194) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43289^2) : False := by
  apply PowerfulCofactorCharts.exclude 43289 1181189194 209 [(-43239,2080),(-7911,42560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor43289Form5.verified
  · exact Cofactor43289Form133.verified
end Cofactor43289
