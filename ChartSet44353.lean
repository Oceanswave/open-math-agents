import LinearChartForms
import Form44353x33
import Form44353x127
namespace Cofactor44353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1162222201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44353^2) : False := by
  apply PowerfulCofactorCharts.exclude 44353 1162222201 211 [(-42175,13728),(-12095,42672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44353Form33.verified
  · exact Cofactor44353Form127.verified
end Cofactor44353
