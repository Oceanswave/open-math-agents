import Form12473x32
namespace Cofactor12473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2707637702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12473^2) : False := by
  apply PowerfulCofactorCharts.exclude 12473 2707637702 112 [(-10425,6848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12473Form32.verified
end Cofactor12473
