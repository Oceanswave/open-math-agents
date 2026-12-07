import Form12097x71
namespace Cofactor12097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2763457017) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12097^2) : False := by
  apply PowerfulCofactorCharts.exclude 12097 2763457017 110 [(-2015,11928)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12097Form71.verified
end Cofactor12097
