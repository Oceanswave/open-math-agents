import Form13721x61
namespace Cofactor13721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2540859543) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13721^2) : False := by
  apply PowerfulCofactorCharts.exclude 13721 2540859543 118 [(-6279,12200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13721Form61.verified
end Cofactor13721
