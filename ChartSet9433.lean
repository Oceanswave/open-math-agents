import Form9433x28
namespace Cofactor9433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3261904772) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9433^2) : False := by
  apply PowerfulCofactorCharts.exclude 9433 3261904772 98 [(-7865,5208)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9433Form28.verified
end Cofactor9433
