import Form5857x9
namespace Cofactor5857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4481819395) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5857^2) : False := by
  apply PowerfulCofactorCharts.exclude 5857 4481819395 77 [(-5695,1368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5857Form9.verified
end Cofactor5857
