import Form3329x25
namespace Cofactor3329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6531736219) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3329^2) : False := by
  apply PowerfulCofactorCharts.exclude 3329 6531736219 58 [(-2079,2600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3329Form25.verified
end Cofactor3329
