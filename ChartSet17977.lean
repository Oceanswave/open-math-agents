import Form17977x51
namespace Cofactor17977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2122069917) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17977^2) : False := by
  apply PowerfulCofactorCharts.exclude 17977 2122069917 135 [(-12775,12648)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17977Form51.verified
end Cofactor17977
