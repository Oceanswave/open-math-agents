import Form2329x5
import Form2329x27
namespace Cofactor2329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8288160935) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2329^2) : False := by
  apply PowerfulCofactorCharts.exclude 2329 8288160935 49 [(-2279,480),(-871,2160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor2329Form5.verified
  · exact Cofactor2329Form27.verified
end Cofactor2329
