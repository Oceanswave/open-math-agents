import Form4217x11
namespace Cofactor4217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5579159367) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4217^2) : False := by
  apply PowerfulCofactorCharts.exclude 4217 5579159367 65 [(-3975,1408)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4217Form11.verified
end Cofactor4217
