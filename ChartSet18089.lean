import Form18089x20
namespace Cofactor18089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2113301503) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18089^2) : False := by
  apply PowerfulCofactorCharts.exclude 18089 2113301503 135 [(-17289,5320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18089Form20.verified
end Cofactor18089
