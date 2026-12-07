import Form7681x25
namespace Cofactor7681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3740755510) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7681^2) : False := by
  apply PowerfulCofactorCharts.exclude 7681 3740755510 88 [(-6431,4200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7681Form25.verified
end Cofactor7681
