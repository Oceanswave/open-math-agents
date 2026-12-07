import IntermediateLock
import LockSeedTo49
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def through (n:ℕ):Prop:=∀ k:ℕ,18 ≤ k → k ≤ n → single k
theorem through18 : through 18:=by
  intro k l r;have eq:k=18:=by omega
  subst k;exact ⟨_,(locked_depth locked18 (show initialCell18.m=2^18 by decide)).2⟩
theorem through_step {s t:Box} {a z:ℕ} (past:through a) (hs:Locked s) (ht:Locked t)
    (sm:s.m=2^a) (tm:t.m=2^z) (idx:t.j < t.m) (nest:Nested s t):through z:=by
  intro k lo hi
  by_cases old:k ≤ a
  · exact past k lo old
  · have reach:Reach t:=⟨z,t.j,tm ▸ idx,(locked_depth ht tm).1⟩
    exact between_locks hs reach sm tm nest k (by omega) hi
theorem through22 : through 22:=through_step through18 locked18 locked22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through24 : through 24:=through_step through22 locked22 locked24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through28 : through 28:=through_step through24 locked24 locked28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through30 : through 30:=through_step through28 locked28 locked30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through35 : through 35:=through_step through30 locked30 locked35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through40 : through 40:=through_step through35 locked35 locked40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through41 : through 41:=through_step through40 locked40 locked41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through45 : through 45:=through_step through41 locked41 locked45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through49 : through 49:=through_step through45 locked45 locked49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
