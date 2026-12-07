import Form12113x52
namespace Cofactor12113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2761022990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12113^2) : False := by
  apply PowerfulCofactorCharts.exclude 12113 2761022990 111 [(-6705,10088)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12113Form52.verified
end Cofactor12113
