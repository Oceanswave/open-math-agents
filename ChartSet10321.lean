import Form10321x36
namespace Cofactor10321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3072014885) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10321^2) : False := by
  apply PowerfulCofactorCharts.exclude 10321 3072014885 102 [(-7729,6840)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10321Form36.verified
end Cofactor10321
