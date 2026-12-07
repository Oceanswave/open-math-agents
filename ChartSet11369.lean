import Form11369x37
namespace Cofactor11369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2880202281) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11369^2) : False := by
  apply PowerfulCofactorCharts.exclude 11369 2880202281 107 [(-8631,7400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11369Form37.verified
end Cofactor11369
