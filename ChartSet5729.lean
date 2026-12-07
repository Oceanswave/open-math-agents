import Form5729x20
import Form5729x52
namespace Cofactor5729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4548329852) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5729^2) : False := by
  apply PowerfulCofactorCharts.exclude 5729 4548329852 76 [(-4929,2920),(-321,5720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor5729Form20.verified
  · exact Cofactor5729Form52.verified
end Cofactor5729
