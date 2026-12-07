import Form6073x12
namespace Cofactor6073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4374908560) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6073^2) : False := by
  apply PowerfulCofactorCharts.exclude 6073 4374908560 78 [(-5785,1848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6073Form12.verified
end Cofactor6073
