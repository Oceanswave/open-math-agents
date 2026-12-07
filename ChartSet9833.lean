import Form9833x37
namespace Cofactor9833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3172832472) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9833^2) : False := by
  apply PowerfulCofactorCharts.exclude 9833 3172832472 100 [(-7095,6808)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9833Form37.verified
end Cofactor9833
