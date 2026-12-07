import Form6121x45
namespace Cofactor6121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4352006962) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6121^2) : False := by
  apply PowerfulCofactorCharts.exclude 6121 4352006962 79 [(-2071,5760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6121Form45.verified
end Cofactor6121
