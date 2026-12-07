import Form4369x12
import Form4369x20
namespace Cofactor4369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5448995776) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4369^2) : False := by
  apply PowerfulCofactorCharts.exclude 4369 5448995776 67 [(-4081,1560),(-3569,2520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor4369Form12.verified
  · exact Cofactor4369Form20.verified
end Cofactor4369
