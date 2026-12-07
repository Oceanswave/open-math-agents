import Form3761x25
namespace Cofactor3761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6021466559) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3761^2) : False := by
  apply PowerfulCofactorCharts.exclude 3761 6021466559 62 [(-2511,2800)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3761Form25.verified
end Cofactor3761
