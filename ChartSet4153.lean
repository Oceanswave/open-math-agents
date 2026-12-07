import Form4153x43
namespace Cofactor4153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5636331745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4153^2) : False := by
  apply PowerfulCofactorCharts.exclude 4153 5636331745 65 [(-455,4128)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4153Form43.verified
end Cofactor4153
