import Form13553x28
namespace Cofactor13553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2561813690) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13553^2) : False := by
  apply PowerfulCofactorCharts.exclude 13553 2561813690 117 [(-11985,6328)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13553Form28.verified
end Cofactor13553
