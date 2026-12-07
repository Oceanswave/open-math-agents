import Form3961x19
import Form3961x44
namespace Cofactor3961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5817029588) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3961^2) : False := by
  apply PowerfulCofactorCharts.exclude 3961 5817029588 63 [(-3239,2280),(-89,3960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor3961Form19.verified
  · exact Cofactor3961Form44.verified
end Cofactor3961
