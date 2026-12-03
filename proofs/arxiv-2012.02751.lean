import OMAStatements.S_arxiv_2012_02751
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2012.02751`: Exterior limits of countable sets in pseudoradial spaces

Suppose for contradiction that `z ∈ closure A \ A` does not lie in `closure (seqClosure A \ A)`.
By regularity (`T3Space`), there is a closed neighborhood `C ∈ 𝓝 z` disjoint from
`closure (seqClosure A \ A)`. Setting `B = A ∩ C`, every neighborhood of `z` meets `B`, whereas
`z ∉ B`, so `B` is not closed and hence not radially closed by pseudoradiality.

Thus some transfinite sequence `f : κ.ord.ToType → B` converges to a point `x ∉ B`. Since `C` is
closed, `x ∈ C` and therefore `x ∉ A`. For each `a ∈ A`, `T1Space` gives a threshold `b a` beyond
which `f` avoids `a`. Enumerating the countable nonempty set `A` as `e : ℕ → X` and taking prefix
maxima `h n = max_{k ≤ n} b (e k)` produces a cofinal sequence `h : ℕ → κ.ord.ToType`, so
`f ∘ h` is an ordinary sequence in `A` converging to `x`. Hence `x ∈ (seqClosure A \ A) ∩ C`,
contradicting the choice of `C`.
-/

namespace OMA.Sub6B55_PseudoradialExterior

open OMA.S_arxiv_2012_02751 Filter
open scoped Topology

private def prefixMax {α : Type*} [LinearOrder α] (b : ℕ → α) : ℕ → α
  | 0 => b 0
  | n + 1 => max (prefixMax b n) (b (n + 1))

private lemma le_prefixMax {α : Type*} [LinearOrder α] (b : ℕ → α) :
    ∀ n : ℕ, b n ≤ prefixMax b n
  | 0 => le_rfl
  | n + 1 => le_max_right (prefixMax b n) (b (n + 1))

private lemma prefixMax_mono {α : Type*} [LinearOrder α] (b : ℕ → α) :
    Monotone (prefixMax b) :=
  monotone_nat_of_le_succ fun n => le_max_left (prefixMax b n) (b (n + 1))

private lemma exists_seq_of_countable_net {X α : Type*} [TopologicalSpace X] [T1Space X]
    [LinearOrder α] [Nonempty α] {A C : Set X} (hA : A.Countable) (hC : IsClosed C)
    {f : α → X} {x : X} (hfA : ∀ i, f i ∈ A) (hfC : ∀ i, f i ∈ C)
    (hfx : Tendsto f atTop (𝓝 x)) (hxB : x ∉ A ∩ C) :
    x ∈ C ∧ x ∈ seqClosure A \ A := by
  have hxC : x ∈ C := hC.mem_of_tendsto hfx (Eventually.of_forall hfC)
  have hxA : x ∉ A := fun h => hxB ⟨h, hxC⟩
  have hAne : A.Nonempty := ⟨f (Classical.arbitrary α), hfA _⟩
  obtain ⟨e, he⟩ := hA.exists_eq_range hAne
  have hbound : ∀ n : ℕ, ∃ b : α, ∀ j : α, b ≤ j → f j ≠ e n := by
    intro n
    have hen : e n ∈ A := by
      rw [he]
      exact Set.mem_range_self n
    have hne : x ≠ e n := fun h => hxA (h ▸ hen)
    exact Filter.eventually_atTop.mp (hfx.eventually_ne hne)
  choose b hb using hbound
  have htop : Tendsto (prefixMax b) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro a
    have hfa : f a ∈ Set.range e := by
      rw [← he]
      exact hfA a
    rcases hfa with ⟨n, hn⟩
    refine ⟨n, fun m hnm => ?_⟩
    have hlt : a < b n := by
      by_contra hnot
      have hba : b n ≤ a := not_lt.mp hnot
      exact hb n a hba hn.symm
    exact le_trans hlt.le (le_trans (le_prefixMax b n) (prefixMax_mono b hnm))
  exact ⟨hxC, ⟨f ∘ prefixMax b, fun n => hfA (prefixMax b n), hfx.comp htop⟩, hxA⟩

private lemma main_proof (X : Type*) [TopologicalSpace X] [T3Space X]
    (hP : Pseudoradial X) (A : Set X) (hA : A.Countable) (z : X) (hz : z ∈ closure A \ A) :
    z ∈ closure (seqClosure A \ A) := by
  by_contra hz_not
  have hnhds : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds hz_not
  obtain ⟨C, hC_nhds, hC_closed, hC_sub⟩ := exists_mem_nhds_isClosed_subset hnhds
  let B : Set X := A ∩ C
  have hz_clB : z ∈ closure B := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨y, hyWC, hyA⟩ := mem_closure_iff_nhds.mp hz.1 (W ∩ C) (Filter.inter_mem hW hC_nhds)
    exact ⟨y, hyWC.1, hyA, hyWC.2⟩
  have hz_notB : z ∉ B := fun h => hz.2 h.1
  have hnot_closed : ¬ IsClosed B := fun hcl => hz_notB (hcl.closure_eq ▸ hz_clB)
  have hnot_rad : ¬ RadiallyClosed B := fun hrad => hnot_closed (hP B hrad)
  apply hnot_rad
  intro κ _ _ f x hfB hfx
  by_contra hxB
  have hx_mem : x ∈ C ∧ x ∈ seqClosure A \ A :=
    exists_seq_of_countable_net hA hC_closed (fun i => (hfB i).1) (fun i => (hfB i).2) hfx hxB
  exact hC_sub hx_mem.1 (subset_closure hx_mem.2)

end OMA.Sub6B55_PseudoradialExterior

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hP A hA z hz
  exact OMA.Sub6B55_PseudoradialExterior.main_proof X hP A hA z hz
