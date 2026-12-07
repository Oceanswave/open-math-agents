import Form9689x35
namespace Cofactor9689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3204191990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9689^2) : False := by
  apply PowerfulCofactorCharts.exclude 9689 3204191990 99 [(-7239,6440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9689Form35.verified
end Cofactor9689
