import Form12577x16
namespace Cofactor12577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2692690638) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12577^2) : False := by
  apply PowerfulCofactorCharts.exclude 12577 2692690638 113 [(-12065,3552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12577Form16.verified
end Cofactor12577
