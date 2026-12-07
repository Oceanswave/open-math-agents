import Form17209x53
namespace Cofactor17209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2184744952) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17209^2) : False := by
  apply PowerfulCofactorCharts.exclude 17209 2184744952 132 [(-11591,12720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17209Form53.verified
end Cofactor17209
