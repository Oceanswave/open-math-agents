import Form16921x36
namespace Cofactor16921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2209465124) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16921^2) : False := by
  apply PowerfulCofactorCharts.exclude 16921 2209465124 131 [(-14329,9000)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16921Form36.verified
end Cofactor16921
