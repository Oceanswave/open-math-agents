import LinearChartForms
import Form27353x28
import Form27353x52
namespace Cofactor27353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1604111395) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27353^2) : False := by
  apply PowerfulCofactorCharts.exclude 27353 1604111395 166 [(-25785,9128),(-21945,16328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27353Form28.verified
  · exact Cofactor27353Form52.verified
end Cofactor27353
