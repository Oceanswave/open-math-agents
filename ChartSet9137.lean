import Form9137x64
namespace Cofactor9137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3331977687) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9137^2) : False := by
  apply PowerfulCofactorCharts.exclude 9137 3331977687 96 [(-945,9088)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9137Form64.verified
end Cofactor9137
