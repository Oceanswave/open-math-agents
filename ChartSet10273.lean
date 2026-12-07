import Form10273x52
namespace Cofactor10273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3081576657) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10273^2) : False := by
  apply PowerfulCofactorCharts.exclude 10273 3081576657 102 [(-4865,9048)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10273Form52.verified
end Cofactor10273
