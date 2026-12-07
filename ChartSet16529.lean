import Form16529x20
namespace Cofactor16529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2244261441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16529^2) : False := by
  apply PowerfulCofactorCharts.exclude 16529 2244261441 129 [(-15729,5080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16529Form20.verified
end Cofactor16529
