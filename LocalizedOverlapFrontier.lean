import PrunedOverlapFrontier
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem graph_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i<2^n) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    t∈fineOverlap n i ↔ t∈meshInterval n i ∧ f t∈meshInterval n i:=by
  have l:=mesh_value hf fit.le
  have r:=mesh_value hf (show i+1≤2^n by omega)
  have ord:=mono_strict hf
  change (_ ∧ point n i≤t ∧ t≤point n (i+1)) ↔ _ ∧ (i:ℝ)/2^n≤f t ∧ f t≤((i:ℝ)+1)/2^n
  rw [←l.2,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←r.2,ord.le_iff_le l.1 T,ord.le_iff_le T r.1]

private theorem scaled_cell (n i:ℕ) (x:ℝ):
    x∈meshInterval n i ↔ (i:ℝ)≤x*2^n ∧ x*2^n≤(i:ℝ)+1:=by
  have p:0<(2:ℝ)^n:=by positivity
  exact and_congr (div_le_iff₀ p) (le_div_iff₀ p)

private theorem scaled_parent {n i k:ℕ} {x:ℝ} (X:x∈meshInterval n i):
    ((2^k*i:ℕ):ℝ)≤x*2^(n+k) ∧ x*2^(n+k)≤((2^k*(i+1):ℕ):ℝ):=by
  obtain ⟨l,r⟩:=(scaled_cell n i x).mp X
  rw [pow_add,←mul_assoc]
  push_cast
  rw [mul_comm ((2:ℝ)^k) (i:ℝ),mul_comm ((2:ℝ)^k) ((i:ℝ)+1)]
  exact ⟨mul_le_mul_of_nonneg_right l (by positivity),mul_le_mul_of_nonneg_right r (by positivity)⟩

private theorem clip_index {P Q j:ℕ} (ne:P<Q) {x y:ℝ}
    (X:x∈Icc (P:ℝ) Q) (Y:y∈Icc (P:ℝ) Q)
    (J:x∈Icc (j:ℝ) (j+1)) (K:y∈Icc (j:ℝ) (j+1)):
    ∃z:ℕ,P≤z ∧ z<Q ∧ x∈Icc (z:ℝ) (z+1) ∧ y∈Icc (z:ℝ) (z+1):=by
  by_cases low:j<P
  · have l:(j:ℝ)+1≤P:=by exact_mod_cast low
    exact ⟨P,le_rfl,ne,⟨X.1,(J.2.trans l).trans (by linarith)⟩,Y.1,(K.2.trans l).trans (by linarith)⟩
  by_cases hi:Q≤j
  · have h:(Q:ℝ)≤j:=by exact_mod_cast hi
    have eq:((Q-1:ℕ):ℝ)+1=Q:=by rw [Nat.cast_sub (by omega : 1≤Q)];push_cast;ring
    exact ⟨Q-1,by omega,by omega,⟨(by linarith : ((Q-1:ℕ):ℝ)≤Q).trans (h.trans J.1),eq ▸ X.2⟩,
      (by linarith : ((Q-1:ℕ):ℝ)≤Q).trans (h.trans K.1),eq ▸ Y.2⟩
  exact ⟨j,by omega,by omega,J,K⟩

theorem localized_frontier {n i:ℕ} (fit:i<2^n) (k:ℕ) {a b:ℚ}
    (inside:Icc (a:ℝ) b⊆fineOverlap n i):
    frontier k (mesh n i) a b=overlapsAt (n+k) a b:=by
  let hf:=MinkowskiConstruction.exists_question
  apply Bool.eq_iff_iff.mpr
  rw [frontier_correct _ _ _ fit]
  simp only [overlapsAt,List.any_eq_true,List.mem_range,intersects_correct]
  have range:2^k*(i+1)≤2^(n+k):=by rw [pow_add,mul_comm (2^n)];gcongr;omega
  constructor
  · rintro ⟨j,_,hi,H⟩;exact ⟨j,hi.trans_le range,H⟩
  · rintro ⟨j,bound,t,seg,coincide⟩
    have parent:=inside seg
    have T:t∈Icc (0:ℝ) 1:=⟨(mesh_value hf fit.le).1.1.trans parent.2.1,
      parent.2.2.trans (mesh_value hf (show i+1≤2^n by omega)).1.2⟩
    obtain ⟨x₁,y₁⟩:=(graph_cell hf fit T).mp parent
    obtain ⟨x₂,y₂⟩:=(graph_cell hf bound T).mp coincide
    obtain ⟨z,L,R,X,Y⟩:=clip_index (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (Nat.two_pow_pos k))
      (scaled_parent (k:=k) x₁) (scaled_parent (k:=k) y₁)
      ((scaled_cell _ _ _).mp x₂) ((scaled_cell _ _ _).mp y₂)
    exact ⟨z,L,R,t,seg,(graph_cell hf (R.trans_le range) T).mpr ⟨(scaled_cell ..).mpr X,(scaled_cell ..).mpr Y⟩⟩
#print axioms graph_cell
#print axioms localized_frontier
end MinkowskiSeparation.LevelTest

