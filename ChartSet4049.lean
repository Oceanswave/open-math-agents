import Form4049x32
namespace Cofactor4049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5732437344) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4049^2) : False := by
  apply PowerfulCofactorCharts.exclude 4049 5732437344 64 [(-2001,3520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4049Form32.verified
end Cofactor4049
