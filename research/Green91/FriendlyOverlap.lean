import FormalConjectures.GreensOpenProblems.«91»

/-! Deterministic restrictions on overlap of positive-margin friendly cuts in Green 91. -/

namespace FriendlyOverlap
open Green91

open scoped Classical in
noncomputable def quadrant {n : ℕ} (s t : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => (w∈s ↔ v∈s) ∧ (w∈t ↔ v∈t)

open scoped Classical in
private noncomputable def signedNeighbor {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v w : Fin n) : ℤ :=
  (if G.Adj v w ∧ (w∈s ↔ v∈s) then 1 else 0) -
  (if G.Adj v w ∧ ¬(w∈s ↔ v∈s) then 1 else 0)

private theorem score_sum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (v : Fin n) : friendliness G s v = ∑ w, signedNeighbor G s v w := by
  classical
  simp [friendliness,signedNeighbor,Finset.sum_sub_distrib]

/-- Pointwise bound on the total margin of a vertex in two different cuts. -/
theorem sum_bound {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Finset (Fin n)) (v : Fin n) :
    friendliness G s v + friendliness G t v ≤ 2 * (((quadrant s t v).card : ℤ)-1) := by
  classical
  let Q := quadrant s t v
  have hv : v ∈ Q := by simp [Q,quadrant]
  have card : (Q.erase v).card+1=Q.card := Finset.card_erase_add_one hv
  have pt (w : Fin n) : signedNeighbor G s v w + signedNeighbor G t v w ≤
      (if w ∈ Q.erase v then (2:ℤ) else 0) := by
    by_cases h : w=v
    · subst w; simp [signedNeighbor]
    · by_cases ha : G.Adj v w <;> by_cases hs : w∈s ↔ v∈s <;> by_cases ht : w∈t ↔ v∈t <;>
        simp [signedNeighbor,Q,quadrant,h,ha,hs,ht]
  rw [score_sum, score_sum, ← Finset.sum_add_distrib]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => pt w)
  calc
    _ ≤ _ := total
    _ = ((Q.erase v).card : ℤ)*2 := by
      rw [← Finset.sum_filter]; simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    _ = _ := by change _ = 2*((Q.card : ℤ)-1); omega

/-- Any occupied quadrant of two cuts with margin at least d contains at least d+1 vertices.
This excludes arbitrarily close pairs at the discrete endpoint of the overlap parameter. -/
theorem quadrant_size {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Finset (Fin n))
    (d : ℕ) (hs : ∀ v, (d : ℤ) ≤ friendliness G s v)
    (ht : ∀ v, (d : ℤ) ≤ friendliness G t v) (v : Fin n) :
    d+1 ≤ (quadrant s t v).card := by
  have := sum_bound G s t v
  have := hs v
  have := ht v
  omega

/-- Any nonempty directed difference of two strictly friendly cuts has at least two vertices. -/
theorem difference_size {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Finset (Fin n))
    (d : ℕ) (hs : ∀ v, (d : ℤ) ≤ friendliness G s v)
    (ht : ∀ v, (d : ℤ) ≤ friendliness G t v) (nonempty : (s\t).Nonempty) :
    d+1 ≤ (s\t).card := by
  classical
  obtain ⟨v,hv⟩ := nonempty
  have mem := Finset.mem_sdiff.mp hv
  have eq : quadrant s t v=s\t := by ext w; simp [quadrant,mem.1,mem.2]
  simpa only [eq] using quadrant_size G s t d hs ht v

/-- Two strictly friendly bisections on at most seven vertices agree up to exchanging sides. -/
theorem small_uniqueness {n : ℕ} (hn : n ≤ 7) (G : SimpleGraph (Fin n))
    (s t : Finset (Fin n)) (cs : s.card = n/2) (ct : t.card = n/2)
    (hs : ∀ v, 0 < friendliness G s v) (ht : ∀ v, 0 < friendliness G t v) :
    s=t ∨ t=sᶜ := by
  classical
  have h₁ (v) : (1 : ℤ) ≤ friendliness G s v := hs v
  have h₂ (v) : (1 : ℤ) ≤ friendliness G t v := ht v
  have two (Q : Finset (Fin n)) (hq : ∀ v∈Q, quadrant s t v=Q) :
      Q.card=0 ∨ 2≤Q.card := by
    by_cases empty : Q.card=0
    · exact .inl empty
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<Q.card)
      exact .inr (by simpa only [hq v hv] using quadrant_size G s t 1 h₁ h₂ v)
  have A := two (s∩t) (by
    intro v hv; obtain ⟨hvs,hvt⟩ := Finset.mem_inter.mp hv
    ext w; simp [quadrant,hvs,hvt])
  have B := two (s\t) (by
    intro v hv; obtain ⟨hvs,hvt⟩ := Finset.mem_sdiff.mp hv
    ext w; simp [quadrant,hvs,hvt])
  have D := two (s∪t)ᶜ (by
    intro v hv; have h := Finset.mem_compl.mp hv
    have hvs : v∉s := fun e => h (Finset.mem_union_left _ e)
    have hvt : v∉t := fun e => h (Finset.mem_union_right _ e)
    ext w; simp [quadrant,hvs,hvt])
  have bcard := Finset.card_sdiff_add_card_inter s t
  have ucard := Finset.card_union_add_card_inter s t
  have dcard := Finset.card_compl (s∪t)
  simp only [Fintype.card_fin] at dcard
  by_cases bzero : (s\t).card=0
  · left
    exact Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp bzero)) (by omega)
  · right
    have azero : (s∩t).card=0 := by omega
    have dzero : (s∪t)ᶜ.card=0 := by omega
    have ae := Finset.card_eq_zero.mp azero
    have de := Finset.card_eq_zero.mp dzero
    ext v
    simp only [Finset.mem_compl]
    constructor
    · intro hvt hvs
      have bad : v∈s∩t := Finset.mem_inter.mpr ⟨hvs,hvt⟩
      simp [ae] at bad
    · intro hvs
      by_contra hvt
      have bad : v∈(s∪t)ᶜ := by simp [hvs,hvt]
      simp [de] at bad

end FriendlyOverlap
#print axioms FriendlyOverlap.small_uniqueness
#print axioms FriendlyOverlap.difference_size
