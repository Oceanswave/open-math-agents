import Form12497x41
namespace Cofactor12497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2704169984) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12497^2) : False := by
  apply PowerfulCofactorCharts.exclude 12497 2704169984 112 [(-9135,8528)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12497Form41.verified
end Cofactor12497
