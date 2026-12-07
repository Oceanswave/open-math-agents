import Form3769x13
namespace Cofactor3769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6012942850) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3769^2) : False := by
  apply PowerfulCofactorCharts.exclude 3769 6012942850 62 [(-3431,1560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3769Form13.verified
end Cofactor3769
