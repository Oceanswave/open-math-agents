import Form9817x4
namespace Cofactor9817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3176278979) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9817^2) : False := by
  apply PowerfulCofactorCharts.exclude 9817 3176278979 100 [(-9785,792)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9817Form4.verified
end Cofactor9817
