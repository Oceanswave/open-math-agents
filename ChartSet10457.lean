import Form10457x16
namespace Cofactor10457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3045321129) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10457^2) : False := by
  apply PowerfulCofactorCharts.exclude 10457 3045321129 103 [(-9945,3232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10457Form16.verified
end Cofactor10457
