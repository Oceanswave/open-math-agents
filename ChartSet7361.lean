import Form7361x31
import Form7361x56
namespace Cofactor7361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3848397784) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7361^2) : False := by
  apply PowerfulCofactorCharts.exclude 7361 3848397784 86 [(-5439,4960),(-1089,7280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor7361Form31.verified
  · exact Cofactor7361Form56.verified
end Cofactor7361
