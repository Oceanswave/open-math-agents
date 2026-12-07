import Form10513x72
namespace Cofactor10513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3034497086) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10513^2) : False := by
  apply PowerfulCofactorCharts.exclude 10513 3034497086 103 [(-145,10512)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10513Form72.verified
end Cofactor10513
