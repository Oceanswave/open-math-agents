import Form10489x45
import Form10489x60
namespace Cofactor10489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3039124167) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10489^2) : False := by
  apply PowerfulCofactorCharts.exclude 10489 3039124167 103 [(-6439,8280),(-3289,9960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10489Form45.verified
  · exact Cofactor10489Form60.verified
end Cofactor10489
