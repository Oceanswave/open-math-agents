import Form4513x47
namespace Cofactor4513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5332460070) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4513^2) : False := by
  apply PowerfulCofactorCharts.exclude 4513 5332460070 68 [(-95,4512)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4513Form47.verified
end Cofactor4513
