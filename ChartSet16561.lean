import Form16561x81
namespace Cofactor16561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2241369526) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16561^2) : False := by
  apply PowerfulCofactorCharts.exclude 16561 2241369526 129 [(-3439,16200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16561Form81.verified
end Cofactor16561
