import Form809x5
namespace Cofactor809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 16772796842) (cop : x.Coprime y) (eq : x^4+y^4=b^3*809^2) : False := by
  apply PowerfulCofactorCharts.exclude 809 16772796842 29 [(-759,280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor809Form5.verified
end Cofactor809
