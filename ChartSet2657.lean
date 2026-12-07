import Form2657x16
namespace Cofactor2657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7591194719) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2657^2) : False := by
  apply PowerfulCofactorCharts.exclude 2657 7591194719 52 [(-2145,1568)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2657Form16.verified
end Cofactor2657
