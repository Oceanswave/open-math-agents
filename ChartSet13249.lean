import Form13249x57
namespace Cofactor13249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2600852767) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13249^2) : False := by
  apply PowerfulCofactorCharts.exclude 13249 2600852767 116 [(-6751,11400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13249Form57.verified
end Cofactor13249
