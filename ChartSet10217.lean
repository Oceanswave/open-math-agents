import Form10217x4
import Form10217x44
namespace Cofactor10217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3092826602) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10217^2) : False := by
  apply PowerfulCofactorCharts.exclude 10217 3092826602 102 [(-10185,808),(-6345,8008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10217Form4.verified
  · exact Cofactor10217Form44.verified
end Cofactor10217
