import Form4801x24
namespace Cofactor4801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5117015083) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4801^2) : False := by
  apply PowerfulCofactorCharts.exclude 4801 5117015083 70 [(-3649,3120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4801Form24.verified
end Cofactor4801
