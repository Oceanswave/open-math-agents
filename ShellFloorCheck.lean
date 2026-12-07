import ExpandedShellTree
namespace MinkowskiSeparation.ShellSearch
open MinkowskiLocalSlopes.Mesh
def betweenFloors : ℕ → ℕ → List Box → Bool
  | 0,_,_=>true
  | t+1,H,rows=>rows.all (fun s=>decide (H ≤ min s.b s.d)) &&
    betweenFloors t (2*H) (next (next rows))

theorem between_sound {e t:ℕ} (pass:betweenFloors t (2^(e+1)) (layer (2*e))=true)
    {f i:ℕ} (lo:e ≤ f) (hi:f < e+t) (idx:i < 2^(2*f)) (meet:Expanded (mesh (2*f) i)) :
    2^(f+1) ≤ min (mesh (2*f) i).b (mesh (2*f) i).d:=by
  induction t generalizing e with
  | zero=>omega
  | succ t ih=>
    obtain ⟨here,tail⟩:=Bool.and_eq_true_iff.mp pass
    rcases eq_or_lt_of_le lo with eq|later
    · subst f
      exact of_decide_eq_true (List.all_eq_true.mp here _ (complete idx meet))
    · apply ih (e:=e+1) _ (by omega) (by omega)
      rw [show 2*(e+1)=2*e+1+1 by omega,pow_succ' 2 (e+1)]
      exact tail

theorem floor_through_128 {e i:ℕ} (lo:12 ≤ e) (hi:e ≤ 128) (idx:i < 2^(2*e))
    (meet:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (e:=12) (t:=117) _ lo (by omega) idx meet
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 5000000 in
  decide +kernel
#print axioms floor_through_128
end MinkowskiSeparation.ShellSearch

