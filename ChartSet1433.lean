import Form1433x8
namespace Cofactor1433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11457073718) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1433^2) : False := by
  apply PowerfulCofactorCharts.exclude 1433 11457073718 38 [(-1305,592)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1433Form8.verified
end Cofactor1433
