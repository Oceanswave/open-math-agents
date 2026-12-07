import Form5153x23
namespace Cofactor5153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4881250242) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5153^2) : False := by
  apply PowerfulCofactorCharts.exclude 5153 4881250242 72 [(-4095,3128)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5153Form23.verified
end Cofactor5153
