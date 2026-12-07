import Form9409x65
namespace Cofactor9409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3267449284) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9409^2) : False := by
  apply PowerfulCofactorCharts.exclude 9409 3267449284 98 [(-959,9360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9409Form65.verified
end Cofactor9409
