import LinearChartForms
import Form34289x8
import Form34289x80
namespace Cofactor34289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1379752812) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34289^2) : False := by
  apply PowerfulCofactorCharts.exclude 34289 1379752812 186 [(-34161,2960),(-21489,26720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor34289Form8.verified
  · exact Cofactor34289Form80.verified
end Cofactor34289
