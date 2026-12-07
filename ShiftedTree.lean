import ShiftedRectangles
namespace MinkowskiProjective.Shifted
open MinkowskiSeparation MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiProjective.Bounds MinkowskiProjective.Bounds.Eight
noncomputable def layer (h:ℝ) : ℕ → Finset ℕ
  | 0=>{0}
  | k+1=>by
    classical
    exact (layer h k).biUnion fun j=>(children h (8*k) j).image fun i=>j*256+i

theorem layer_card (h:ℝ) (k:ℕ) : (layer h k).card≤64^k:=by
  classical
  induction k with
  | zero=>simp [layer]
  | succ k ih=>
    simp only [layer,pow_succ]
    apply le_trans (Finset.card_biUnion_le_card_mul _ _ 64 ?_) (Nat.mul_le_mul_right 64 ih)
    intro z hz
    exact Finset.card_image_le.trans (children_le ..)

theorem mem_layer {h x:ℝ} {k i:ℕ} (low:i<2^(8*k))
    (hit:Traces (mesh (8*k) i) h x) : i∈layer h k:=by
  classical
  induction k generalizing i with
  | zero=>simp at low;simpa [layer] using low
  | succ k ih=>
    rw [Nat.mul_succ,pow_add] at low
    rw [Nat.mul_succ] at hit
    have hi:i/256<2^(8*k):= (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa using low)
    have prev:Traces (mesh (8*k) (i/256)) h x:=ancestor (t:=8) hit
    have split:i/256*256+i%256=i:=by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨i/256,ih hi prev,Finset.mem_image.mpr ⟨i%256,?_,split⟩⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),x,split.symm ▸ hit⟩
#print axioms mem_layer
#print axioms layer_card
end MinkowskiProjective.Shifted

