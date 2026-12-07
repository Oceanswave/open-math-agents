import Form17153x32
import Form17153x88
namespace Cofactor17153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2189497444) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17153^2) : False := by
  apply PowerfulCofactorCharts.exclude 17153 2189497444 131 [(-15105,8128),(-1665,17072)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17153Form32.verified
  · exact Cofactor17153Form88.verified
end Cofactor17153
