import Form17833x12
import Form17833x52
namespace Cofactor17833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2133478290) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17833^2) : False := by
  apply PowerfulCofactorCharts.exclude 17833 2133478290 134 [(-17545,3192),(-12425,12792)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17833Form12.verified
  · exact Cofactor17833Form52.verified
end Cofactor17833
