import RationalCrossingApproximants
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem approximant_occurs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (path:∀ k:ℕ,x∈descentCell n i k) {p q:ℕ} (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))) (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    ∃ k j:ℕ,j∈({descent n i k,descent n i k+1}:Finset ℕ) ∧ (p:ℝ)/q=point (n+k) j := by
  by_contra! none
  let I:=fun k:ℕ=>Ioo (point (n+k) (descent n i k)) (point (n+k) (descent n i k+1))
  have keep (k:ℕ):(p:ℝ)/q∈I k:=by
    induction k with
    | zero=>exact inside
    | succ k ih=>
      rcases keep_approximant_child hf (descent_reversed rev k) qp (path (k+1)) ih approx with end_|h
      · obtain ⟨j,mem,eq⟩:=end_
        exact False.elim (none (k+1) j mem eq)
      · exact h
  let k:=q+2^q
  let j:=descent n i k
  let b:=(vertex (n+k) j).2
  have w:reversedEdge (n+k) j:=descent_reversed rev k
  have sum:=rational_interior_sum w.1 qp (keep k)
  have bq:b≤q:=(Nat.le_add_right _ _).trans sum
  have h:n+k+2 < b+2^b:=(arithmetic_height w).1
  have P:2^b≤2^q:=Nat.pow_le_pow_right (by decide) bq
  dsimp[k] at h;omega

theorem inward_approximant {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (fx:f x=x) (path:∀ k:ℕ,x∈descentCell n i k) {p q:ℕ} (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))) (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    let r:=(p:ℝ)/q
    (r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r) := by
  obtain ⟨k,j,mem,eq⟩:=approximant_occurs hf rev path qp inside approx
  obtain ⟨a,b,c,d⟩:=endpoint_toward hf fx (descent_reversed rev k) (path k)
  dsimp only;rw [eq]
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨c,d⟩

theorem inward_improves {x r y:ℝ} (toward:(r < y ∧ y < x) ∨ (x < y ∧ y < r)):
    0 < |y-r| ∧ |y-r| < |x-r| ∧ |x-y| < |x-r| := by
  rcases toward with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_pos (sub_pos.mpr a),abs_of_pos (sub_pos.mpr (a.trans b)),abs_of_pos (sub_pos.mpr b)]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [abs_of_neg (sub_neg.mpr b),abs_of_neg (sub_neg.mpr (a.trans b)),abs_of_neg (sub_neg.mpr a)]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem good_approximants_eventually_inside {x a b:ℝ} (inside:x∈Ioo a b):
    ∃ Q:ℕ,∀ p q:ℕ,Q < q → (q:ℝ)^2*|x-(p:ℝ)/q|≤1 → (p:ℝ)/q∈Ioo a b := by
  let ε:=min (x-a) (b-x)
  have ep:0<ε:=lt_min (sub_pos.mpr inside.1) (sub_pos.mpr inside.2)
  obtain ⟨Q,large⟩:=exists_nat_gt (1/ε)
  refine ⟨Q,?_⟩
  intro p q tall close
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have qt:(Q:ℝ)<q:=by exact_mod_cast tall
  have one:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have e:1<(q:ℝ)*ε:=(div_lt_iff₀ ep).mp (large.trans qt)
  have small:= (le_div_iff₀ (sq_pos_of_pos qp)).mpr (by linarith only [close] : |x-(p:ℝ)/q| * (q:ℝ)^2≤1)
  have sq: (q:ℝ)≤(q:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_left one qp.le]
  have smaller:1/(q:ℝ)^2≤1/(q:ℝ):=one_div_le_one_div_of_le qp sq
  have eps:1/(q:ℝ)<ε:=(div_lt_iff₀ qp).mpr (by linarith only [e])
  have near:=abs_lt.mp (small.trans_lt (smaller.trans_lt eps))
  have l:ε≤x-a:=min_le_left ..;have r:ε≤b-x:=min_le_right ..
  constructor <;> linarith only [near.1,near.2,l,r]

theorem descending_approximation_law {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i):
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∀ k:ℕ,x∈descentCell n i k) ∧
      ∃ Q:ℕ,∀ p q:ℕ,Q < q → (q:ℝ)^2*|x-(p:ℝ)/q|≤1 →
        let r:=(p:ℝ)/q;(r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r) := by
  obtain ⟨x,⟨fixed,path⟩,_⟩:=descending_fixed hf rev
  obtain ⟨inside,seed,_⟩:=reversed_cell_images hf rev (path 0)
  obtain ⟨Q,good⟩:=good_approximants_eventually_inside inside
  exact ⟨x,seed,fixed,path,Q,fun p q large close=>inward_approximant hf rev fixed path (by omega) (good p q large close) close⟩

#print axioms approximant_occurs
#print axioms inward_approximant
#print axioms inward_improves
#print axioms descending_approximation_law
end MinkowskiSeparation.MixedGrowth.Chords

