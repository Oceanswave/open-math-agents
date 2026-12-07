import Divisors17
import FactorCover
import DivGroup0
import DivGroup1
import DivGroup2
import DivGroup3
import DivGroup4
import DivGroup5
import DivGroup6
import DivGroup7
import DivGroup8
import DivGroup9
import DivGroup10
import DivGroup11
import DivGroup12
import DivGroup13
import DivGroup14
import DivGroup15
import DivGroup16
import DivGroup17
import DivGroup18
import DivGroup19
import DivGroup20
import DivGroup21
namespace PowerfulEuclid.Five
open PowerfulEuclid.Divisors PowerfulEuclid.MoreDivisors
set_option maxRecDepth 12000 in
theorem all_divisors : ∀ d∈divisors,ExcludesDivisor d := by
  let ordered := group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10++group11++group12++group13++group14++group15++group16++group17++group18++group19++group20++group21++extra
  have cover : divisors.all (fun z => ordered.contains z)=true := by decide +kernel
  intro d given
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp cover d given)
  simp only [ordered,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact all0 d h
  · exact all1 d h
  · exact all2 d h
  · exact all3 d h
  · exact all4 d h
  · exact all5 d h
  · exact all6 d h
  · exact all7 d h
  · exact all8 d h
  · exact all9 d h
  · exact all10 d h
  · exact all11 d h
  · exact all12 d h
  · exact all13 d h
  · exact all14 d h
  · exact all15 d h
  · exact all16 d h
  · exact all17 d h
  · exact all18 d h
  · exact all19 d h
  · exact all20 d h
  · exact all21 d h
  · exact allExtra d h
theorem excluded {b k x y : ℕ} (eligible : ∀ p∈b.primeFactors,p%8=1) (many : 5≤b.primeFactors.card)
    (pos : 0<b) (top : b≤30071232849) (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (cap : x^4+y^4<3088257489493360278725196965477359217) : False := by
  obtain ⟨D,mem,dv⟩ := chosen many pos top eligible
  exact all_divisors D mem b k x y dv xp xy yp cop eq cap
end PowerfulEuclid.Five
