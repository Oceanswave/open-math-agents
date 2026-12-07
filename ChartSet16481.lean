import Form16481x55
namespace Cofactor16481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2248616854) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16481^2) : False := by
  apply PowerfulCofactorCharts.exclude 16481 2248616854 129 [(-10431,12760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16481Form55.verified
end Cofactor16481
