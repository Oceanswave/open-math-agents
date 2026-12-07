import Form3673x37
namespace Cofactor3673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6117263887) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3673^2) : False := by
  apply PowerfulCofactorCharts.exclude 3673 6117263887 61 [(-935,3552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3673Form37.verified
end Cofactor3673
