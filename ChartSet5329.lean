import Form5329x48
namespace Cofactor5329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4773174966) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5329^2) : False := by
  apply PowerfulCofactorCharts.exclude 5329 4773174966 74 [(-721,5280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5329Form48.verified
end Cofactor5329
