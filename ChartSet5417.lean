import Form5417x44
namespace Cofactor5417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4721340008) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5417^2) : False := by
  apply PowerfulCofactorCharts.exclude 5417 4721340008 74 [(-1545,5192)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5417Form44.verified
end Cofactor5417
