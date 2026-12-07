import Form7673x28
namespace Cofactor7673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3743355175) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7673^2) : False := by
  apply PowerfulCofactorCharts.exclude 7673 3743355175 88 [(-6105,4648)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7673Form28.verified
end Cofactor7673
