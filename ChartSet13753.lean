import Form13753x8
import Form13753x48
namespace Cofactor13753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2536916690) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13753^2) : False := by
  apply PowerfulCofactorCharts.exclude 13753 2536916690 118 [(-13625,1872),(-9145,10272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor13753Form8.verified
  · exact Cofactor13753Form48.verified
end Cofactor13753
