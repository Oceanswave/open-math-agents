import FareyChordBudget
import SlopeTwoCriterion
open private MinkowskiSeparation.FareySlopes.path_child from FareySlopeOscillation
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh Bisection MixedGrowth.Chords CenterGrowth

theorem covered_path (p:ℕ→Box) (step:∀n,(p (n+1)=(p n).left ∨ p (n+1)=(p n).right))
    (K:ℝ) (m h:ℕ)
    (ok:∀k≤h,Band (K*(p (m+k)).m) (((p (m+k)).b:ℝ)*(p (m+k)).d)):
    Survives (p m).b (p m).d (K*(p m).m) h:=by
  induction h generalizing m with
  | zero=>rw [Survives];simpa using ok 0 le_rfl
  | succ h ih=>
    rw [Survives]
    refine ⟨by simpa using ok 0 (Nat.zero_le _),?_⟩
    have next:=ih (m+1) (fun k fit=>by
      simpa only [show m+1+k=m+(k+1) by omega] using ok (k+1) (by omega))
    rcases step m with eq|eq
    · left
      rw [eq] at next
      simpa only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show K*(2*((p m).m:ℝ))=2*(K*(p m).m) by ring] using next
    · right
      rw [eq] at next
      simpa only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show K*(2*((p m).m:ℝ))=2*(K*(p m).m) by ring] using next

theorem escapes_in_34 (p:ℕ→Box) (step:∀n,p (n+1)=(p n).left ∨ p (n+1)=(p n).right)
    (K:ℝ) (m:ℕ):∃k≤34,27*(K*(p (m+k)).m)≥100*((p (m+k)).b:ℝ)*(p (m+k)).d ∨
       K*(p (m+k)).m<((p (m+k)).b:ℝ)*(p (m+k)).d:=by
  by_contra! all_
  apply leaves_chord_band (Nat.cast_nonneg (p m).b) (Nat.cast_nonneg (p m).d) (K*(p m).m)
  apply covered_path p step
  intro k fit
  have H:=all_ k fit
  exact ⟨by linarith only [H.1],H.2⟩

theorem canonical_steep_in_34 (n:ℕ):∃k≤34,37*(path (n+k)).m<10*(path (n+k)).b*(path (n+k)).d:=by
  obtain ⟨k,fit,h|h⟩:=escapes_in_34 path MinkowskiSeparation.FareySlopes.path_child (37/10) n
  · have g:((path (n+k)).m:ℝ) ≤ ((path (n+k)).b:ℝ)*(path (n+k)).d:=by
      rw [show (path (n+k)).m=2^(16+(n+k)) from congrArg Box.m (shape _).1]
      exact_mod_cast product_large (n+k)
    have pos:0<((path (n+k)).m:ℝ):=by rw [show (path (n+k)).m=2^(16+(n+k)) from congrArg Box.m (shape _).1];positivity
    exfalso;nlinarith only [h,g,pos]
  · exact ⟨k,fit,by exact_mod_cast (show 37*((path (n+k)).m:ℝ)<10*((path (n+k)).b:ℝ)*(path (n+k)).d by linarith only [h])⟩

def downBox (n i k:ℕ):Box:=mesh (n+k) (descent n i k)
theorem down_step (n i k:ℕ):downBox n i (k+1)=(downBox n i k).left ∨ downBox n i (k+1)=(downBox n i k).right:=by
  let m:=n+k
  let j:=descent n i k
  have E:=child_parent m j
  have D:reversedChild m j=2*j ∨ reversedChild m j=2*j+1:=by omega
  rcases D with H|H
  · exact Or.inl (by change mesh (m+1) (reversedChild m j)=(mesh m j).left;rw [H,mesh_left])
  · exact Or.inr (by change mesh (m+1) (reversedChild m j)=(mesh m j).right;rw [H,mesh_right])
theorem descent_flat_in_34 {n i:ℕ} (rev:reversedEdge n i) (base:ℕ):∃k≤34,
    100*(downBox n i (base+k)).b*(downBox n i (base+k)).d≤27*(downBox n i (base+k)).m:=by
  obtain ⟨k,fit,h|h⟩:=escapes_in_34 (downBox n i) (down_step n i) 1 base
  · exact ⟨k,fit,by simpa only [one_mul] using (show 100*(downBox n i (base+k)).b*(downBox n i (base+k)).d≤27*(1*(downBox n i (base+k)).m) by exact_mod_cast h)⟩
  · have A:=reversed_edge_area (descent_reversed rev (base+k))
    dsimp only at A
    dsimp [downBox,mesh] at h
    push_cast at h
    rw [one_mul] at h
    have B:2^(n+(base+k))<(vertex (n+(base+k)) (descent n i (base+k))).2*(vertex (n+(base+k)) (descent n i (base+k)+1)).2:=by exact_mod_cast h
    omega
#print axioms escapes_in_34
#print axioms canonical_steep_in_34
#print axioms descent_flat_in_34
end MinkowskiSeparation.ChordOscillation
