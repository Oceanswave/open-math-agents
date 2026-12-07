import Form5657x44
namespace Cofactor5657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4586841310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5657^2) : False := by
  apply PowerfulCofactorCharts.exclude 5657 4586841310 76 [(-1785,5368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5657Form44.verified
end Cofactor5657
