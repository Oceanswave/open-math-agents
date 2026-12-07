import Form4337x44
namespace Cofactor4337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5475766069) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4337^2) : False := by
  apply PowerfulCofactorCharts.exclude 4337 5475766069 66 [(-465,4312)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4337Form44.verified
end Cofactor4337
