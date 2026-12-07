import Form12809x53
namespace Cofactor12809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2660077873) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12809^2) : False := by
  apply PowerfulCofactorCharts.exclude 12809 2660077873 114 [(-7191,10600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12809Form53.verified
end Cofactor12809
