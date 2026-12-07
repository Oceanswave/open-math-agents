import Form9721x64
namespace Cofactor9721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3197156330) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9721^2) : False := by
  apply PowerfulCofactorCharts.exclude 9721 3197156330 99 [(-1529,9600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9721Form64.verified
end Cofactor9721
