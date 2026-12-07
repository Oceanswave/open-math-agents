import Form8713x8
namespace Cofactor8713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3439215254) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8713^2) : False := by
  apply PowerfulCofactorCharts.exclude 8713 3439215254 94 [(-8585,1488)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8713Form8.verified
end Cofactor8713
