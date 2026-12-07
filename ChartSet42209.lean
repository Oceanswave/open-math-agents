import LinearChartForms
import Form42209x47
namespace Cofactor42209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1201252927) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42209^2) : False := by
  apply PowerfulCofactorCharts.exclude 42209 1201252927 206 [(-37791,18800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42209Form47.verified
end Cofactor42209
