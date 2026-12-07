import Form9649x57
namespace Cofactor9649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3213041217) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9649^2) : False := by
  apply PowerfulCofactorCharts.exclude 9649 3213041217 99 [(-3151,9120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9649Form57.verified
end Cofactor9649
