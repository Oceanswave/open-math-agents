import Form11801x40
namespace Cofactor11801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2809475791) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11801^2) : False := by
  apply PowerfulCofactorCharts.exclude 11801 2809475791 109 [(-8601,8080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11801Form40.verified
end Cofactor11801
