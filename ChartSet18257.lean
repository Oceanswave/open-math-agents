import Form18257x64
namespace Cofactor18257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2100317208) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18257^2) : False := by
  apply PowerfulCofactorCharts.exclude 18257 2100317208 136 [(-10065,15232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18257Form64.verified
end Cofactor18257
