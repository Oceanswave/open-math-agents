import LinearChartForms
import Form27857x31
import Form27857x44
namespace Cofactor27857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1584704428) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27857^2) : False := by
  apply PowerfulCofactorCharts.exclude 27857 1584704428 167 [(-25935,10168),(-23985,14168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27857Form31.verified
  · exact Cofactor27857Form44.verified
end Cofactor27857
