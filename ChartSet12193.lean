import Form12193x23
import Form12193x68
namespace Cofactor12193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2748932770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12193^2) : False := by
  apply PowerfulCofactorCharts.exclude 12193 2748932770 111 [(-11135,4968),(-2945,11832)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor12193Form23.verified
  · exact Cofactor12193Form68.verified
end Cofactor12193
