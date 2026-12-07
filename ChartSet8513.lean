import Form8513x7
namespace Cofactor8513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3492872601) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8513^2) : False := by
  apply PowerfulCofactorCharts.exclude 8513 3492872601 93 [(-8415,1288)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8513Form7.verified
end Cofactor8513
