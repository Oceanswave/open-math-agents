import LinearChartForms
import Form28817x16
namespace Cofactor28817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1549311187) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28817^2) : False := by
  apply PowerfulCofactorCharts.exclude 28817 1549311187 170 [(-28305,5408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28817Form16.verified
end Cofactor28817
