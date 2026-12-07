import Form6089x40
namespace Cofactor6089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4367241267) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6089^2) : False := by
  apply PowerfulCofactorCharts.exclude 6089 4367241267 79 [(-2889,5360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6089Form40.verified
end Cofactor6089
