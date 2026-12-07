import Form5801x5
namespace Cofactor5801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4510616706) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5801^2) : False := by
  apply PowerfulCofactorCharts.exclude 5801 4510616706 77 [(-5751,760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5801Form5.verified
end Cofactor5801
