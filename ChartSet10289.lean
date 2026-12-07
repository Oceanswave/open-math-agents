import Form10289x17
namespace Cofactor10289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3078381140) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10289^2) : False := by
  apply PowerfulCofactorCharts.exclude 10289 3078381140 102 [(-9711,3400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10289Form17.verified
end Cofactor10289
