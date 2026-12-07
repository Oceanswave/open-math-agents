import LinearChartForms
import Form31529x40
import Form31529x77
namespace Cofactor31529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1459142487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31529^2) : False := by
  apply PowerfulCofactorCharts.exclude 31529 1459142487 178 [(-28329,13840),(-19671,24640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31529Form40.verified
  · exact Cofactor31529Form77.verified
end Cofactor31529
