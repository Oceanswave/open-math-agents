import Form6329x20
namespace Cofactor6329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4256125616) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6329^2) : False := by
  apply PowerfulCofactorCharts.exclude 6329 4256125616 80 [(-5529,3080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6329Form20.verified
end Cofactor6329
