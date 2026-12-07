import Form18169x75
namespace Cofactor18169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2107093550) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18169^2) : False := by
  apply PowerfulCofactorCharts.exclude 18169 2107093550 135 [(-6919,16800)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18169Form75.verified
end Cofactor18169
