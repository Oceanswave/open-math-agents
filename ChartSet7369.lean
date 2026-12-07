import Form7369x12
namespace Cofactor7369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3845611992) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7369^2) : False := by
  apply PowerfulCofactorCharts.exclude 7369 3845611992 86 [(-7081,2040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7369Form12.verified
end Cofactor7369
