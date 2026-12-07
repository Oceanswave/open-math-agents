import Form6977x44
namespace Cofactor6977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3988338576) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6977^2) : False := by
  apply PowerfulCofactorCharts.exclude 6977 3988338576 84 [(-3105,6248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6977Form44.verified
end Cofactor6977
