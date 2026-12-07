import LinearChartForms
import Form24929x55
import Form24929x73
namespace Cofactor24929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1706480235) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24929^2) : False := by
  apply PowerfulCofactorCharts.exclude 24929 1706480235 158 [(-18879,16280),(-14271,20440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor24929Form55.verified
  · exact Cofactor24929Form73.verified
end Cofactor24929
