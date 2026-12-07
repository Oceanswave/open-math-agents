import Form17041x20
namespace Cofactor17041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2199080445) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17041^2) : False := by
  apply PowerfulCofactorCharts.exclude 17041 2199080445 131 [(-16241,5160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17041Form20.verified
end Cofactor17041
