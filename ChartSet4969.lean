import Form4969x37
namespace Cofactor4969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5001018985) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4969^2) : False := by
  apply PowerfulCofactorCharts.exclude 4969 5001018985 71 [(-2231,4440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4969Form37.verified
end Cofactor4969
