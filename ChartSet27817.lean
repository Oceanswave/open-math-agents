import LinearChartForms
import Form27817x59
namespace Cofactor27817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1586223236) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27817^2) : False := by
  apply PowerfulCofactorCharts.exclude 27817 1586223236 167 [(-20855,18408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27817Form59.verified
end Cofactor27817
