import Form11273x53
namespace Cofactor11273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2896530881) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11273^2) : False := by
  apply PowerfulCofactorCharts.exclude 11273 2896530881 107 [(-5655,9752)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11273Form53.verified
end Cofactor11273
