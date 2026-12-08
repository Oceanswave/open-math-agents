import RigidityThreshold
import SignedBisection
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def descentCell (n i k:ℕ): Set ℝ:=Bisection.cell (n+k) (descent n i k)

theorem descentCell_nested (n i k:ℕ):descentCell n i (k+1)⊆descentCell n i k := by
  intro z hz
  change z∈Bisection.cell (n+k) (descent n i k)
  rw [←Bisection.children]
  change z∈Bisection.cell ((n+k)+1) (reversedChild (n+k) (descent n i k)) at hz
  unfold reversedChild at hz;split at hz
  · exact Or.inl hz
  · exact Or.inr hz

theorem unique_descent_value (n i:ℕ) {x y:ℝ}
    (X:∀ k,x∈descentCell n i k) (Y:∀ k,y∈descentCell n i k):x=y:=by
  by_contra diff
  obtain ⟨k,high⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have ex:1 < (2:ℝ)^k*|x-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr diff))).mp high
  have big:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k≤n+k by omega)) (abs_nonneg (x-y))
  obtain ⟨L,R⟩:=Bisection.mem_cell.mp (X k)
  obtain ⟨L',R'⟩:=Bisection.mem_cell.mp (Y k)
  have cap:(2:ℝ)^(n+k)*|x-y|≤1:=by
    rw [←abs_of_nonneg (show 0≤(2:ℝ)^(n+k) by positivity),←abs_mul,abs_le]
    constructor <;> nlinarith only [L,R,L',R']
  linarith only [ex,big,cap]

theorem reversed_cell_images {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (inside:x∈Bisection.cell n i):
    x∈Ioo (point n i) (point n (i+1)) ∧ x∈Ioo (5/12:ℝ) (3/7) ∧ f x∈Bisection.cell n i := by
  obtain ⟨l,r,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨a,A⟩:=mesh_value hf rev.1.le
  obtain ⟨b,B⟩:=mesh_value hf rev.1
  change (i:ℝ)/2^n≤x ∧ x≤((i:ℝ)+1)/2^n at inside
  push_cast at B
  rw [←A,←B] at inside
  have X:=up.trans_le inside.1
  have Y:=inside.2.trans_lt dn
  have unit:x∈Icc (0:ℝ) 1:=⟨a.1.trans X.le,Y.le.trans b.2⟩
  have F:=Orbit.increasing hf a unit X.le
  have G:=Orbit.increasing hf unit b Y.le
  exact ⟨⟨X,Y⟩,⟨l.trans X,Y.trans r⟩,A ▸ F,B ▸ G⟩

theorem descending_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    ∃! x:ℝ,f x=x ∧ ∀ k,x∈descentCell n i k := by
  let I:=descentCell n i
  have occ (k:ℕ):(I k).Nonempty:=Set.nonempty_Icc.mpr (by
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^(n+k));linarith)
  obtain ⟨x,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I (descentCell_nested n i)
    occ isCompact_Icc (fun _=>isClosed_Icc)
  have X:=mem_iInter.mp h
  have Y (k:ℕ):f x∈I k:=(reversed_cell_images hf (descent_reversed rev k) (X k)).2.2
  exact ⟨x,⟨unique_descent_value n i Y X,X⟩,fun _ good=>unique_descent_value n i good.2 X⟩

theorem endpoint_toward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    {n i:ℕ} (rev:reversedEdge n i) (inside:x∈Bisection.cell n i):
    point n i < f (point n i) ∧ f (point n i) < x ∧ x < f (point n (i+1)) ∧ f (point n (i+1)) < point n (i+1) := by
  obtain ⟨_,_,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨g,seed,_⟩:=reversed_cell_images hf rev inside
  have xunit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have L:=Orbit.increasing hf (mesh_value hf rev.1.le).1 xunit g.1.le
  have R:=Orbit.increasing hf xunit (mesh_value hf rev.1).1 g.2.le
  rw [fixed] at L R
  have no (j:ℕ) (fit:j≤2^n):x≠f (point n j):=by
    rw [(mesh_value hf fit).2];exact Orbit.no_left_dyadic hf half fixed n j
  exact ⟨up,L.lt_of_ne (no i rev.1.le).symm,R.lt_of_ne (no (i+1) rev.1),dn⟩

#print axioms descending_fixed
#print axioms endpoint_toward
end MinkowskiSeparation.MixedGrowth.Chords

