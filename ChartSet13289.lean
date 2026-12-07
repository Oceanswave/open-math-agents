import Form13289x8
import Form13289x80
namespace Cofactor13289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2595631086) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13289^2) : False := by
  apply PowerfulCofactorCharts.exclude 13289 2595631086 116 [(-13161,1840),(-489,13280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor13289Form8.verified
  · exact Cofactor13289Form80.verified
end Cofactor13289
