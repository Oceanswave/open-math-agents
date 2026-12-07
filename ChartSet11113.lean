import Form11113x72
namespace Cofactor11113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2924266561) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11113^2) : False := by
  apply PowerfulCofactorCharts.exclude 11113 2924266561 106 [(-745,11088)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11113Form72.verified
end Cofactor11113
