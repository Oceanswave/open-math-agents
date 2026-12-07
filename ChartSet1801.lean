import Form1801x24
namespace Cofactor1801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9837740424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1801^2) : False := by
  apply PowerfulCofactorCharts.exclude 1801 9837740424 43 [(-649,1680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1801Form24.verified
end Cofactor1801
