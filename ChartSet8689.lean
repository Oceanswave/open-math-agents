import Form8689x15
namespace Cofactor8689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3445545343) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8689^2) : False := by
  apply PowerfulCofactorCharts.exclude 8689 3445545343 94 [(-8239,2760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8689Form15.verified
end Cofactor8689
