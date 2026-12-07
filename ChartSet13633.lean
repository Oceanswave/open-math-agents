import Form13633x33
namespace Cofactor13633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2551781853) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13633^2) : False := by
  apply PowerfulCofactorCharts.exclude 13633 2551781853 117 [(-11455,7392)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13633Form33.verified
end Cofactor13633
