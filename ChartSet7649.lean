import Form7649x55
namespace Cofactor7649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3751181349) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7649^2) : False := by
  apply PowerfulCofactorCharts.exclude 7649 3751181349 88 [(-1599,7480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7649Form55.verified
end Cofactor7649
