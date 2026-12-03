import OMAStatements.S_mo_499500
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-499500`.

Suppose `p : Sentence` forces commutativity and is implied in all unital rings by every
commutativity-forcing sentence.
1. For each `n ≥ 1`, the sentence `∀ x, x = 0 ∨ x = 1 ∨ ... ∨ x = n - 1` forces commutativity
   and holds in `ZMod n`, so `p` holds in `ZMod r` for every prime `r`.
2. Let `K` be the ultraproduct of `{ZMod r | r prime}` over a non-principal ultrafilter extending
   the cofinite filter. Then `K` is an integral domain of characteristic `0`, Łoś's theorem for
   one-variable formulas gives `p.val.Holds (0 : K)`, and for every finite set `S ⊆ ℤ[X]` there
   exists `α ∈ K` avoiding the roots of all nonzero polynomials in `S`.
3. Form the noncommutative skew polynomial ring `D = SkewPoly K` over `K[x]` twisted by the shift
   `x ↦ x + 1`. Every element of `D` either lies in the embedded copy of `K` or is transcendental
   over `ℤ`. Hence `K` and `D` realize the exact same zero-sets of polynomials in `atoms p.val`,
   so `p.val.Holds (0 : D)` by structural induction on `Formula`.
4. Since `p` forces commutativity, `D` must be commutative, contradicting `S * X ≠ X * S` in `D`.
-/

namespace OMA.S_mo_499500_Proof

noncomputable section

open OMA.S_mo_499500

/-! ### Step 1: Every prime field `ZMod r` satisfies a commutativity-forcing sentence -/

private def negF (φ : Formula) : Formula :=
  .implies φ .falsum

private def orF (φ ψ : Formula) : Formula :=
  .implies (negF φ) ψ

private def eqNatF (k : ℕ) : Formula :=
  .vanishes (Polynomial.X - Polynomial.C (k : ℤ))

private def isFinNatF : ℕ → Formula
  | 0 => .falsum
  | k + 1 => orF (eqNatF k) (isFinNatF k)

private lemma eqNatF_holds {R : Type} [Ring R] (k : ℕ) (x : R) :
    (eqNatF k).Holds x ↔ x = (k : R) := by
  simp [eqNatF, Formula.Holds, sub_eq_zero]

private lemma isFinNatF_holds {R : Type} [Ring R] :
    ∀ (n : ℕ) (x : R), (isFinNatF n).Holds x ↔ ∃ k < n, x = (k : R)
  | 0, x => by simp [isFinNatF, Formula.Holds]
  | k + 1, x => by
    rw [isFinNatF, orF, negF, Formula.Holds, Formula.Holds, Formula.Holds,
      eqNatF_holds, isFinNatF_holds k x]
    constructor
    · intro h
      by_cases hx : x = (k : R)
      · exact ⟨k, Nat.lt_succ_self k, hx⟩
      · rcases h hx with ⟨j, hj, hxj⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
    · rintro ⟨j, hj, rfl⟩ hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ⟨j, hlt, rfl⟩
      · exact (hne rfl).elim

private def finSentence (n : ℕ) : Sentence :=
  ⟨.forallX (isFinNatF n), trivial⟩

private lemma finSentence_forcesComm (n : ℕ) : ForcesCommutativity (finSentence n) := by
  intro R _ h x y
  have hx : ∃ a < n, x = (a : R) := (isFinNatF_holds n x).mp (h x)
  have hy : ∃ b < n, y = (b : R) := (isFinNatF_holds n y).mp (h y)
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, rfl⟩
  rw [← Nat.cast_mul, mul_comm a b, Nat.cast_mul]

private lemma finSentence_holds_zmod (n : ℕ) [NeZero n] :
    (finSentence n).val.Holds (0 : ZMod n) := by
  intro x
  rw [isFinNatF_holds]
  exact ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩

/-! ### Step 2: Ultraproduct of prime fields -/

private abbrev Primes : Type := {r : ℕ // Nat.Prime r}

private lemma primes_infinite : Infinite Primes := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let M : ℕ := (@Finset.univ Primes hfin).sup Subtype.val
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hle : q ≤ M :=
    Finset.le_sup (f := Subtype.val) (@Finset.mem_univ Primes hfin (⟨q, hq_prime⟩ : Primes))
  omega

private lemma cofinite_primes_neBot : (Filter.cofinite : Filter Primes).NeBot :=
  @Filter.cofinite_neBot Primes primes_infinite

private def primeUF : Ultrafilter Primes :=
  @Ultrafilter.of Primes Filter.cofinite cofinite_primes_neBot

private lemma primeUF_eventually_gt (N : ℕ) :
    ∀ᶠ i : Primes in (primeUF : Filter Primes), N < i.1 := by
  have hfin : ({i : Primes | i.1 ≤ N} : Set Primes).Finite :=
    (Set.finite_le_nat N).preimage (Subtype.val_injective.injOn)
  have hcof : {i : Primes | N < i.1} ∈ (Filter.cofinite : Filter Primes) := by
    rw [Filter.mem_cofinite]
    have hcompl : ({i : Primes | N < i.1} : Set Primes)ᶜ = {i : Primes | i.1 ≤ N} := by
      ext i
      simp [not_lt]
    rw [hcompl]
    exact hfin
  exact (@Ultrafilter.of_le Primes Filter.cofinite cofinite_primes_neBot) hcof

private abbrev ProdRing : Type := ∀ i : Primes, ZMod i.1

private def ultraIdeal : Ideal ProdRing where
  carrier := {f : ProdRing | ∀ᶠ i : Primes in (primeUF : Filter Primes), f i = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := fun {f g} hf hg => (hf.and hg).mono fun i ⟨h1, h2⟩ => by simp [h1, h2]
  smul_mem' := fun r {f} hf => hf.mono fun i hi => by simp [hi]

private abbrev UltraField : Type := ProdRing ⧸ ultraIdeal

private lemma ultraIdeal_not_eventually_false {p : Primes → Prop}
    (h1 : ∀ᶠ i in (primeUF : Filter Primes), p i)
    (h2 : ∀ᶠ i in (primeUF : Filter Primes), ¬ p i) : False := by
  have hbot : ∀ᶠ _ : Primes in (primeUF : Filter Primes), False :=
    (h1.and h2).mono fun _ ⟨ha, hb⟩ => hb ha
  exact (Filter.eventually_const (f := (primeUF : Filter Primes))).mp hbot

private lemma zmod_one_ne_zero (p : ℕ) [Fact p.Prime] : (1 : ZMod p) ≠ 0 :=
  one_ne_zero

private lemma zmod_mul_eq_zero (p : ℕ) [Fact p.Prime] (a b : ZMod p) (h : a * b = 0) :
    a = 0 ∨ b = 0 :=
  mul_eq_zero.mp h

private instance ultraField_nontrivial : Nontrivial UltraField := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : Ideal.Quotient.mk ultraIdeal (1 : ProdRing) = 0 := (map_one _).trans h
  have hmem : (1 : ProdRing) ∈ ultraIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp h1
  have hne : ∀ᶠ i : Primes in (primeUF : Filter Primes), (1 : ZMod i.1) ≠ 0 :=
    Filter.Eventually.of_forall fun i => @zmod_one_ne_zero i.1 ⟨i.2⟩
  exact ultraIdeal_not_eventually_false hmem hne

private instance ultraField_noZeroDivisors : NoZeroDivisors UltraField where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hab
    have hor : ∀ᶠ i : Primes in (primeUF : Filter Primes), f i = 0 ∨ g i = 0 :=
      hab.mono fun i hi => @zmod_mul_eq_zero i.1 ⟨i.2⟩ (f i) (g i) hi
    rcases (Ultrafilter.eventually_or (f := primeUF)).mp hor with hf | hg
    · exact Or.inl ((Ideal.Quotient.eq_zero_iff_mem).mpr hf)
    · exact Or.inr ((Ideal.Quotient.eq_zero_iff_mem).mpr hg)

private instance ultraField_isDomain : IsDomain UltraField :=
  NoZeroDivisors.to_isDomain UltraField

private instance ultraField_charZero : CharZero UltraField := by
  refine ⟨fun m n hmn => ?_⟩
  by_contra hne
  have hpos_dvd : ∀ d : ℕ, 0 < d → (d : UltraField) = 0 → False := by
    intro d hd h0
    have hmem : ((d : ProdRing)) ∈ ultraIdeal := by
      have hcast : Ideal.Quotient.mk ultraIdeal (d : ProdRing) = (d : UltraField) := map_natCast _ d
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (hcast.trans h0)
    have hdvd : ∀ᶠ i : Primes in (primeUF : Filter Primes), i.1 ∣ d :=
      hmem.mono fun i hi => (ZMod.natCast_eq_zero_iff d i.1).mp (by simpa using hi)
    have hgt : ∀ᶠ i : Primes in (primeUF : Filter Primes), d < i.1 := primeUF_eventually_gt d
    have hnot : ∀ᶠ i : Primes in (primeUF : Filter Primes), ¬ (i.1 ∣ d) :=
      hgt.mono fun i hi hdiv => not_le_of_gt hi (Nat.le_of_dvd hd hdiv)
    exact ultraIdeal_not_eventually_false hdvd hnot
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_dvd (n - m) (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub (le_of_lt hlt), hmn, sub_self]
  · refine hpos_dvd (m - n) (Nat.sub_pos_of_lt hgt) ?_
    rw [Nat.cast_sub (le_of_lt hgt), hmn, sub_self]

/-! ### Step 3: Łoś's theorem for `Formula` and avoiding finitely many nonzero polynomials -/

private lemma eval₂_ultraField_mk (g : Polynomial ℤ) (f : ProdRing) :
    g.eval₂ (Int.castRingHom UltraField) (Ideal.Quotient.mk ultraIdeal f) =
      Ideal.Quotient.mk ultraIdeal (fun i : Primes => g.eval₂ (Int.castRingHom (ZMod i.1)) (f i)) := by
  have h1 : (Ideal.Quotient.mk ultraIdeal) (g.eval₂ (Int.castRingHom ProdRing) f) =
      g.eval₂ (Int.castRingHom UltraField) (Ideal.Quotient.mk ultraIdeal f) := by
    rw [Polynomial.hom_eval₂, RingHom.eq_intCast' ((Ideal.Quotient.mk ultraIdeal).comp (Int.castRingHom ProdRing))]
  rw [← h1]
  congr 1
  funext i
  have h2 := Polynomial.hom_eval₂ (p := g) (f := Int.castRingHom ProdRing)
    (g := Pi.evalRingHom (fun j : Primes => ZMod j.1) i) f
  rw [RingHom.eq_intCast' ((Pi.evalRingHom (fun j : Primes => ZMod j.1) i).comp (Int.castRingHom ProdRing))] at h2
  exact h2

private lemma los_formula : ∀ (φ : Formula) (f : ProdRing),
    φ.Holds (Ideal.Quotient.mk ultraIdeal f) ↔
      ∀ᶠ i : Primes in (primeUF : Filter Primes), φ.Holds (f i)
  | .falsum, _ => by
    simp only [Formula.Holds]
    exact (Filter.eventually_const (f := (primeUF : Filter Primes))).symm
  | .vanishes g, f => by
    simp only [Formula.Holds]
    rw [eval₂_ultraField_mk, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  | .implies l r, f => by
    simp only [Formula.Holds]
    rw [los_formula l f, los_formula r f, ← Ultrafilter.eventually_imp (f := primeUF)]
  | .forallX body, _ => by
    classical
    simp only [Formula.Holds]
    constructor
    · intro h
      by_contra hnot
      have hev : ∀ᶠ i : Primes in (primeUF : Filter Primes), ∃ x : ZMod i.1, ¬ body.Holds x := by
        have h1 := (Ultrafilter.eventually_not (f := primeUF)).mpr hnot
        exact h1.mono fun i hi => by
          push Not at hi
          exact hi
      let g : ProdRing := fun i =>
        if hex : ∃ x : ZMod i.1, ¬ body.Holds x then Classical.choose hex else 0
      have hbad : ∀ᶠ i : Primes in (primeUF : Filter Primes), ¬ body.Holds (g i) :=
        hev.mono fun i hi => by
          dsimp only [g]
          rw [dif_pos hi]
          exact Classical.choose_spec hi
      have hgood : ∀ᶠ i : Primes in (primeUF : Filter Primes), body.Holds (g i) :=
        (los_formula body g).mp (h (Ideal.Quotient.mk ultraIdeal g))
      exact ultraIdeal_not_eventually_false hgood hbad
    · intro h x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [los_formula body g]
      exact h.mono fun i hi => hi (g i)

private lemma exists_nonroot_zmod (p : ℕ) [Fact p.Prime] (F : Polynomial ℤ)
    (hL : F.leadingCoeff.natAbs < p) (hD : F.natDegree < p) (hF : F ≠ 0) :
    ∃ x : ZMod p, F.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0 := by
  let Fp : Polynomial (ZMod p) := F.map (Int.castRingHom (ZMod p))
  have hlc_ne : (F.leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ F.leadingCoeff.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd F.leadingCoeff p).mp h0)
    have hpos : 0 < F.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF)
    exact not_le_of_gt hL (Nat.le_of_dvd hpos hdvd)
  have hFp_ne : Fp ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff F.natDegree) h0
    simp only [Fp, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero,
      Int.coe_castRingHom] at hc
    exact hlc_ne hc
  have hdeg : Fp.natDegree ≤ F.natDegree := Polynomial.natDegree_map_le
  have hcard : Fp.roots.toFinset.card < Fintype.card (ZMod p) := by
    calc
      Fp.roots.toFinset.card ≤ Multiset.card Fp.roots := Multiset.toFinset_card_le _
      _ ≤ Fp.natDegree := Polynomial.card_roots' Fp
      _ ≤ F.natDegree := hdeg
      _ < p := hD
      _ = Fintype.card (ZMod p) := (ZMod.card p).symm
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Fp.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hFp_ne, Polynomial.IsRoot.def]
    rw [show Fp.eval x = F.eval₂ (Int.castRingHom (ZMod p)) x by simp [Fp, Polynomial.eval_map]]
    exact hall x
  exact not_le_of_gt hcard (Finset.card_le_card hsub)

private lemma exists_avoiding_ultraField (S : Finset (Polynomial ℤ)) :
    ∃ α : UltraField, ∀ g ∈ S, g ≠ 0 → g.eval₂ (Int.castRingHom UltraField) α ≠ 0 := by
  classical
  let S' : Finset (Polynomial ℤ) := S.filter (fun g => g ≠ 0)
  let F : Polynomial ℤ := ∏ g ∈ S', g
  have hF_ne : F ≠ 0 := by
    intro h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨g, hg, hg0⟩
    exact (Finset.mem_filter.mp hg).2 hg0
  let N : ℕ := max F.leadingCoeff.natAbs F.natDegree
  have hev : ∀ᶠ i : Primes in (primeUF : Filter Primes),
      ∃ x : ZMod i.1, F.eval₂ (Int.castRingHom (ZMod i.1)) x ≠ 0 :=
    (primeUF_eventually_gt N).mono fun i hi =>
      @exists_nonroot_zmod i.1 ⟨i.2⟩ F
        (lt_of_le_of_lt (le_max_left _ _) hi)
        (lt_of_le_of_lt (le_max_right _ _) hi) hF_ne
  let f : ProdRing := fun i =>
    if hex : ∃ x : ZMod i.1, F.eval₂ (Int.castRingHom (ZMod i.1)) x ≠ 0 then
      Classical.choose hex
    else 0
  have hF_ev : ∀ᶠ i : Primes in (primeUF : Filter Primes),
      F.eval₂ (Int.castRingHom (ZMod i.1)) (f i) ≠ 0 :=
    hev.mono fun i hi => by
      dsimp only [f]
      rw [dif_pos hi]
      exact Classical.choose_spec hi
  refine ⟨Ideal.Quotient.mk ultraIdeal f, fun g hgS hg0 hzero => ?_⟩
  have hgS' : g ∈ S' := Finset.mem_filter.mpr ⟨hgS, hg0⟩
  have hg_ev : ∀ᶠ i : Primes in (primeUF : Filter Primes),
      g.eval₂ (Int.castRingHom (ZMod i.1)) (f i) = 0 := by
    rw [eval₂_ultraField_mk, Ideal.Quotient.eq_zero_iff_mem] at hzero
    exact hzero
  have hF_zero : ∀ᶠ i : Primes in (primeUF : Filter Primes),
      F.eval₂ (Int.castRingHom (ZMod i.1)) (f i) = 0 :=
    hg_ev.mono fun i hi => by
      dsimp only [F]
      rw [Polynomial.eval₂_finsetProd]
      exact Finset.prod_eq_zero hgS' hi
  exact ultraIdeal_not_eventually_false hF_zero hF_ev

/-! ### Step 4: Noncommutative skew polynomial ring over `K[x]` -/

private def shiftHom (K : Type) [CommRing K] : Polynomial K →+* Polynomial K :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)

private def unshiftHom (K : Type) [CommRing K] : Polynomial K →+* Polynomial K :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)

private lemma unshiftHom_comp_shiftHom (K : Type) [CommRing K] :
    (unshiftHom K).comp (shiftHom K) = RingHom.id (Polynomial K) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [shiftHom, unshiftHom]
  · simp [shiftHom, unshiftHom]

private lemma shiftHom_injective (K : Type) [CommRing K] : Function.Injective (shiftHom K) := by
  intro p q h
  have hp := congrArg (unshiftHom K) h
  have hid : ∀ r : Polynomial K, unshiftHom K (shiftHom K r) = r := fun r =>
    RingHom.congr_fun (unshiftHom_comp_shiftHom K) r
  exact (hid p).symm.trans (hp.trans (hid q))

private def shiftIter (K : Type) [CommRing K] : ℕ → (Polynomial K →+* Polynomial K)
  | 0 => RingHom.id _
  | n + 1 => (shiftHom K).comp (shiftIter K n)

private lemma shiftIter_add (K : Type) [CommRing K] :
    ∀ (m n : ℕ) (p : Polynomial K), shiftIter K m (shiftIter K n p) = shiftIter K (m + n) p
  | 0, n, p => by simp [shiftIter]
  | m + 1, n, p => by
    simp only [shiftIter, RingHom.comp_apply, shiftIter_add K m n p, Nat.succ_add]

private lemma shiftIter_injective (K : Type) [CommRing K] :
    ∀ n : ℕ, Function.Injective (shiftIter K n)
  | 0 => Function.injective_id
  | n + 1 => (shiftHom_injective K).comp (shiftIter_injective K n)

private structure SkewPoly (K : Type) [CommRing K] where
  toFinsupp : ℕ →₀ Polynomial K

private lemma SkewPoly.ext {K : Type} [CommRing K] {a b : SkewPoly K}
    (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a; cases b; congr

private instance {K : Type} [CommRing K] : Zero (SkewPoly K) := ⟨⟨0⟩⟩
private instance {K : Type} [CommRing K] : One (SkewPoly K) := ⟨⟨Finsupp.single 0 1⟩⟩
private instance {K : Type} [CommRing K] : Add (SkewPoly K) := ⟨fun a b => ⟨a.toFinsupp + b.toFinsupp⟩⟩
private instance {K : Type} [CommRing K] : Neg (SkewPoly K) := ⟨fun a => ⟨-a.toFinsupp⟩⟩
private instance {K : Type} [CommRing K] : Mul (SkewPoly K) :=
  ⟨fun a b => ⟨a.toFinsupp.sum fun i p => b.toFinsupp.sum fun j q =>
    Finsupp.single (i + j) (p * shiftIter K i q)⟩⟩

private lemma sp_mul_inner_zero {K : Type} [CommRing K] (i : ℕ) (p : Polynomial K) (j : ℕ) :
    Finsupp.single (i + j) (p * shiftIter K i 0) = 0 := by
  simp

private lemma sp_mul_inner_add {K : Type} [CommRing K] (i : ℕ) (p : Polynomial K)
    (j : ℕ) (q₁ q₂ : Polynomial K) :
    Finsupp.single (i + j) (p * shiftIter K i (q₁ + q₂)) =
      Finsupp.single (i + j) (p * shiftIter K i q₁) +
        Finsupp.single (i + j) (p * shiftIter K i q₂) := by
  rw [map_add, mul_add, Finsupp.single_add]

private lemma sp_mul_outer_zero {K : Type} [CommRing K] (c : ℕ →₀ Polynomial K) (i : ℕ) :
    (c.sum fun j q => Finsupp.single (i + j) ((0 : Polynomial K) * shiftIter K i q)) = 0 := by
  simp [Finsupp.sum]

private lemma sp_mul_outer_add {K : Type} [CommRing K] (c : ℕ →₀ Polynomial K) (i : ℕ)
    (p₁ p₂ : Polynomial K) :
    (c.sum fun j q => Finsupp.single (i + j) ((p₁ + p₂) * shiftIter K i q)) =
      (c.sum fun j q => Finsupp.single (i + j) (p₁ * shiftIter K i q)) +
        (c.sum fun j q => Finsupp.single (i + j) (p₂ * shiftIter K i q)) := by
  simp only [Finsupp.sum, add_mul, Finsupp.single_add, Finset.sum_add_distrib]

private instance {K : Type} [CommRing K] : Ring (SkewPoly K) :=
  Ring.ofMinimalAxioms
    (fun a b c => SkewPoly.ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp))
    (fun a => SkewPoly.ext (zero_add a.toFinsupp))
    (fun a => SkewPoly.ext (neg_add_cancel a.toFinsupp))
    (fun a b c => by
      apply SkewPoly.ext
      change (a.toFinsupp.sum fun i p => b.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)).sum
          (fun k r => c.toFinsupp.sum fun l s => Finsupp.single (k + l) (r * shiftIter K k s)) =
        a.toFinsupp.sum fun i p =>
          (b.toFinsupp.sum fun j q => c.toFinsupp.sum fun l s =>
            Finsupp.single (j + l) (q * shiftIter K j s)).sum
            (fun m t => Finsupp.single (i + m) (p * shiftIter K i t))
      rw [Finsupp.sum_sum_index (sp_mul_outer_zero c.toFinsupp) (sp_mul_outer_add c.toFinsupp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [Finsupp.sum_sum_index (sp_mul_outer_zero c.toFinsupp) (sp_mul_outer_add c.toFinsupp)]
      rw [Finsupp.sum_sum_index (sp_mul_inner_zero i (a.toFinsupp i))
        (sp_mul_inner_add i (a.toFinsupp i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Finsupp.sum_single_index (sp_mul_outer_zero c.toFinsupp (i + j))]
      rw [Finsupp.sum_sum_index (sp_mul_inner_zero i (a.toFinsupp i))
        (sp_mul_inner_add i (a.toFinsupp i))]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      rw [Finsupp.sum_single_index (sp_mul_inner_zero i (a.toFinsupp i) (j + l))]
      rw [map_mul, shiftIter_add, mul_assoc, Nat.add_assoc])
    (fun a => by
      apply SkewPoly.ext
      change (Finsupp.single 0 (1 : Polynomial K)).sum
          (fun i p => a.toFinsupp.sum fun j q => Finsupp.single (i + j) (p * shiftIter K i q)) =
        a.toFinsupp
      rw [Finsupp.sum_single_index (sp_mul_outer_zero a.toFinsupp 0)]
      simp [shiftIter])
    (fun a => by
      apply SkewPoly.ext
      change (a.toFinsupp.sum fun i p => (Finsupp.single 0 (1 : Polynomial K)).sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) = a.toFinsupp
      have h : (a.toFinsupp.sum fun i p => (Finsupp.single 0 (1 : Polynomial K)).sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) =
          a.toFinsupp.sum fun i p => Finsupp.single i p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [Finsupp.sum_single_index (sp_mul_inner_zero i (a.toFinsupp i) 0)]
        simp
      rw [h, Finsupp.sum_single])
    (fun a b c => by
      apply SkewPoly.ext
      change (a.toFinsupp.sum fun i p => (b.toFinsupp + c.toFinsupp).sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) =
        (a.toFinsupp.sum fun i p => b.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) +
        (a.toFinsupp.sum fun i p => c.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q))
      have h : ∀ i ∈ a.toFinsupp.support,
          ((b.toFinsupp + c.toFinsupp).sum fun j q =>
            Finsupp.single (i + j) (a.toFinsupp i * shiftIter K i q)) =
          (b.toFinsupp.sum fun j q => Finsupp.single (i + j) (a.toFinsupp i * shiftIter K i q)) +
          (c.toFinsupp.sum fun j q => Finsupp.single (i + j) (a.toFinsupp i * shiftIter K i q)) :=
        fun i _ => Finsupp.sum_add_index' (sp_mul_inner_zero i (a.toFinsupp i))
          (sp_mul_inner_add i (a.toFinsupp i))
      simp only [Finsupp.sum] at h ⊢
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib])
    (fun a b c => by
      apply SkewPoly.ext
      change ((a.toFinsupp + b.toFinsupp).sum fun i p => c.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) =
        (a.toFinsupp.sum fun i p => c.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q)) +
        (b.toFinsupp.sum fun i p => c.toFinsupp.sum fun j q =>
          Finsupp.single (i + j) (p * shiftIter K i q))
      exact Finsupp.sum_add_index' (sp_mul_outer_zero c.toFinsupp) (sp_mul_outer_add c.toFinsupp))

private lemma zero_toFinsupp {K : Type} [CommRing K] :
    (0 : SkewPoly K).toFinsupp = 0 := rfl

private lemma one_toFinsupp {K : Type} [CommRing K] :
    (1 : SkewPoly K).toFinsupp = Finsupp.single 0 1 := rfl

private def polyHom (K : Type) [CommRing K] : Polynomial K →+* SkewPoly K where
  toFun p := ⟨Finsupp.single 0 p⟩
  map_one' := rfl
  map_mul' p q := by
    apply SkewPoly.ext
    apply Eq.symm
    change (Finsupp.single 0 p).sum (fun i r => (Finsupp.single 0 q).sum fun j s =>
      Finsupp.single (i + j) (r * shiftIter K i s)) = Finsupp.single 0 (p * q)
    rw [Finsupp.sum_single_index (sp_mul_outer_zero (Finsupp.single 0 q) 0),
      Finsupp.sum_single_index (sp_mul_inner_zero 0 p 0)]
    simp [shiftIter]
  map_zero' := SkewPoly.ext (Finsupp.single_zero 0)
  map_add' p q := SkewPoly.ext (Finsupp.single_add 0 p q)

private lemma polyHom_injective (K : Type) [CommRing K] : Function.Injective (polyHom K) := by
  intro p q h
  have h0 := congrArg (fun u : SkewPoly K => u.toFinsupp 0) h
  simpa [polyHom] using h0

private def constHom (K : Type) [CommRing K] : K →+* SkewPoly K :=
  (polyHom K).comp Polynomial.C

private lemma constHom_injective (K : Type) [CommRing K] : Function.Injective (constHom K) :=
  (polyHom_injective K).comp Polynomial.C_injective

private lemma skewPoly_not_comm (K : Type) [CommRing K] [Nontrivial K] :
    ¬ ∀ a b : SkewPoly K, a * b = b * a := by
  intro hcomm
  let s : SkewPoly K := ⟨Finsupp.single 1 1⟩
  let x : SkewPoly K := ⟨Finsupp.single 0 Polynomial.X⟩
  have h1 := congrArg (fun u : SkewPoly K => u.toFinsupp 1) (hcomm s x)
  have hsx : (s * x).toFinsupp 1 = Polynomial.X + 1 := by
    change ((Finsupp.single 1 (1 : Polynomial K)).sum fun i p =>
      (Finsupp.single 0 Polynomial.X).sum fun j q =>
        Finsupp.single (i + j) (p * shiftIter K i q)) 1 = Polynomial.X + 1
    rw [Finsupp.sum_single_index (sp_mul_outer_zero (Finsupp.single 0 Polynomial.X) 1),
      Finsupp.sum_single_index (sp_mul_inner_zero 1 1 0)]
    simp [shiftIter, shiftHom]
  have hxs : (x * s).toFinsupp 1 = Polynomial.X := by
    change ((Finsupp.single 0 (Polynomial.X : Polynomial K)).sum fun i p =>
      (Finsupp.single 1 1).sum fun j q =>
        Finsupp.single (i + j) (p * shiftIter K i q)) 1 = Polynomial.X
    rw [Finsupp.sum_single_index (sp_mul_outer_zero (Finsupp.single 1 1) 0),
      Finsupp.sum_single_index (sp_mul_inner_zero 0 Polynomial.X 1)]
    simp [shiftIter]
  rw [hsx, hxs] at h1
  have h0 := congrArg (fun q : Polynomial K => q.coeff 0) h1
  simp at h0

/-! ### Step 5: Every element of `SkewPoly K` outside `K` is transcendental over `ℤ` -/

private def spDeg {K : Type} [CommRing K] (d : SkewPoly K) : ℕ :=
  d.toFinsupp.support.sup id

private lemma spDeg_ge_of_ne_zero {K : Type} [CommRing K] {d : SkewPoly K} {k : ℕ}
    (hk : d.toFinsupp k ≠ 0) : k ≤ spDeg d :=
  Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hk)

private lemma coeff_eq_zero_of_gt_spDeg {K : Type} [CommRing K] {d : SkewPoly K} {k : ℕ}
    (hk : spDeg d < k) : d.toFinsupp k = 0 := by
  by_contra h
  exact (not_le_of_gt hk) (spDeg_ge_of_ne_zero h)

private lemma leading_ne_zero {K : Type} [CommRing K] {d : SkewPoly K} (hd : d ≠ 0) :
    d.toFinsupp (spDeg d) ≠ 0 := by
  have hne : d.toFinsupp ≠ 0 := fun h => hd (SkewPoly.ext h)
  have hsupp : d.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup d.toFinsupp.support hsupp id
  change d.toFinsupp (d.toFinsupp.support.sup id) ≠ 0
  rw [hsup]
  exact Finsupp.mem_support_iff.mp hk

private lemma toFinsupp_mul_apply {K : Type} [CommRing K] (a b : SkewPoly K) (k : ℕ) :
    (a * b).toFinsupp k = ∑ i ∈ a.toFinsupp.support, ∑ j ∈ b.toFinsupp.support,
      (Finsupp.single (i + j) (a.toFinsupp i * shiftIter K i (b.toFinsupp j))) k := by
  change (a.toFinsupp.sum fun i p => b.toFinsupp.sum fun j q =>
    Finsupp.single (i + j) (p * shiftIter K i q)) k = _
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finsupp.finsetSum_apply]

private lemma sp_mul_deg {K : Type} [CommRing K] [IsDomain K] {a b : SkewPoly K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 ∧ spDeg (a * b) = spDeg a + spDeg b := by
  let n := spDeg a
  let m := spDeg b
  have hn_mem : n ∈ a.toFinsupp.support := Finsupp.mem_support_iff.mpr (leading_ne_zero ha)
  have hm_mem : m ∈ b.toFinsupp.support := Finsupp.mem_support_iff.mpr (leading_ne_zero hb)
  have hlead : (a * b).toFinsupp (n + m) = a.toFinsupp n * shiftIter K n (b.toFinsupp m) := by
    rw [toFinsupp_mul_apply]
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j hj hjm
        have hle : j ≤ m := Finset.le_sup (f := id) hj
        exact Finsupp.single_eq_of_ne (by omega)
      · intro hm_not; exact (hm_not hm_mem).elim
    · intro i hi hin
      have hle : i ≤ n := Finset.le_sup (f := id) hi
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlej : j ≤ m := Finset.le_sup (f := id) hj
      exact Finsupp.single_eq_of_ne (by omega)
    · intro hn_not; exact (hn_not hn_mem).elim
  have hlead_ne : (a * b).toFinsupp (n + m) ≠ 0 := by
    rw [hlead]
    refine mul_ne_zero (leading_ne_zero ha) ?_
    intro h0
    have h0' : shiftIter K n (b.toFinsupp m) = shiftIter K n 0 := by rw [map_zero]; exact h0
    exact leading_ne_zero hb (shiftIter_injective K n h0')
  have hne : a * b ≠ 0 := fun h => hlead_ne (by rw [h, zero_toFinsupp]; rfl)
  have hge : n + m ≤ spDeg (a * b) := spDeg_ge_of_ne_zero hlead_ne
  have hle : spDeg (a * b) ≤ n + m := by
    refine Finset.sup_le fun k hk => ?_
    change k ≤ n + m
    by_contra hgt
    have hzero : (a * b).toFinsupp k = 0 := by
      rw [toFinsupp_mul_apply]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hli : i ≤ n := Finset.le_sup (f := id) hi
      have hlj : j ≤ m := Finset.le_sup (f := id) hj
      exact Finsupp.single_eq_of_ne (by omega)
    exact Finsupp.mem_support_iff.mp hk hzero
  exact ⟨hne, le_antisymm hle hge⟩

private lemma sp_pow_deg {K : Type} [CommRing K] [IsDomain K] {d : SkewPoly K} (hd : d ≠ 0) :
    ∀ k : ℕ, d ^ k ≠ 0 ∧ spDeg (d ^ k) = k * spDeg d
  | 0 => by
    have h1_ne : (1 : SkewPoly K) ≠ 0 := by
      intro h
      have h0 := congrArg (fun u : SkewPoly K => u.toFinsupp 0) h
      rw [one_toFinsupp, zero_toFinsupp] at h0
      simp at h0
    have h1_deg : spDeg (1 : SkewPoly K) = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      refine Finset.sup_le fun k hk => ?_
      have hmem : k ∈ (Finsupp.single 0 (1 : Polynomial K)).support := by
        rwa [one_toFinsupp] at hk
      have hk0 : k = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
      exact le_of_eq hk0
    simpa [pow_zero] using And.intro h1_ne h1_deg
  | k + 1 => by
    obtain ⟨ih_ne, ih_deg⟩ := sp_pow_deg hd k
    obtain ⟨hmul_ne, hmul_deg⟩ := sp_mul_deg ih_ne hd
    rw [pow_succ, hmul_deg, ih_deg, Nat.succ_mul]
    exact ⟨hmul_ne, rfl⟩

private lemma toFinsupp_finsetSum {K : Type} [CommRing K] {ι : Type} (s : Finset ι)
    (f : ι → SkewPoly K) : (∑ k ∈ s, f k).toFinsupp = ∑ k ∈ s, (f k).toFinsupp := by
  classical
  refine Finset.induction_on s rfl fun a t hat ih => ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  exact congrArg (fun u => (f a).toFinsupp + u) ih

private lemma intCast_mul_toFinsupp {K : Type} [CommRing K] (c : ℤ) (u : SkewPoly K) (k : ℕ) :
    ((Int.castRingHom (SkewPoly K)) c * u).toFinsupp k = Polynomial.C (c : K) * u.toFinsupp k := by
  have hc : (Int.castRingHom (SkewPoly K)) c = constHom K (c : K) := by
    have h := RingHom.eq_intCast' ((constHom K).comp (Int.castRingHom K))
    exact (RingHom.congr_fun h c).symm
  rw [hc]
  change ((Finsupp.single 0 (Polynomial.C (c : K))).sum fun i p =>
    u.toFinsupp.sum fun j q => Finsupp.single (i + j) (p * shiftIter K i q)) k = _
  rw [Finsupp.sum_single_index (sp_mul_outer_zero u.toFinsupp 0)]
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases hk : k ∈ u.toFinsupp.support
  · rw [Finset.sum_eq_single k]
    · simp [shiftIter]
    · intro j _ hjk
      exact Finsupp.single_eq_of_ne (by omega)
    · intro hk_not; exact (hk_not hk).elim
  · have huk : u.toFinsupp k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [huk, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    exact Finsupp.single_eq_of_ne (by omega)

private lemma skewPoly_dichotomy {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    (d : SkewPoly K) :
    (∃ c : K, d = constHom K c) ∨
      (∀ g : Polynomial ℤ, g ≠ 0 → g.eval₂ (Int.castRingHom (SkewPoly K)) d ≠ 0) := by
  by_cases hdeg : spDeg d = 0
  · let q : Polynomial K := d.toFinsupp 0
    have hd_eq : d = polyHom K q := by
      apply SkewPoly.ext
      ext k
      rcases k with _ | k
      · simp [polyHom, q]
      · rw [coeff_eq_zero_of_gt_spDeg (by omega)]
        simp [polyHom]
    by_cases hqdeg : q.natDegree = 0
    · left
      refine ⟨q.coeff 0, ?_⟩
      rw [hd_eq]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
      rfl
    · right
      intro g hg h0
      rw [hd_eq] at h0
      have hhom : g.eval₂ (Int.castRingHom (SkewPoly K)) (polyHom K q) =
          polyHom K (g.eval₂ (Int.castRingHom (Polynomial K)) q) := by
        rw [Polynomial.hom_eval₂,
          RingHom.eq_intCast' ((polyHom K).comp (Int.castRingHom (Polynomial K)))]
      rw [hhom] at h0
      have hq0 : g.eval₂ (Int.castRingHom (Polynomial K)) q = 0 := by
        apply polyHom_injective K
        rw [map_zero]
        exact h0
      let gK : Polynomial K := g.map (Int.castRingHom K)
      have hgK_ne : gK ≠ 0 := by
        intro h
        have hmap : g.map (Int.castRingHom K) = (0 : Polynomial ℤ).map (Int.castRingHom K) := by
          rw [Polynomial.map_zero]; exact h
        exact hg (Polynomial.map_injective (Int.castRingHom K) Int.cast_injective hmap)
      have hcomp : gK.comp q = 0 := by
        have h1 : gK.comp q = g.eval₂ (Polynomial.C.comp (Int.castRingHom K)) q := by
          change (g.map (Int.castRingHom K)).eval₂ Polynomial.C q = _
          rw [Polynomial.eval₂_map]
        rw [h1, RingHom.eq_intCast' (Polynomial.C.comp (Int.castRingHom K))]
        exact hq0
      by_cases hgKdeg : gK.natDegree = 0
      · have hc : gK = Polynomial.C (gK.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgKdeg
        have hc0 : gK.coeff 0 ≠ 0 := fun h => hgK_ne (by rw [hc, h, map_zero])
        rw [hc, Polynomial.C_comp] at hcomp
        exact hc0 (Polynomial.C_injective (hcomp.trans (map_zero _).symm))
      · have hpos : 0 < (gK.comp q).natDegree := by
          rw [Polynomial.natDegree_comp]
          exact Nat.mul_pos (Nat.pos_of_ne_zero hgKdeg) (Nat.pos_of_ne_zero hqdeg)
        rw [hcomp, Polynomial.natDegree_zero] at hpos
        omega
  · right
    have hd_pos : 0 < spDeg d := Nat.pos_of_ne_zero hdeg
    have hd_ne : d ≠ 0 := by
      intro h0
      apply hdeg
      rw [h0]
      unfold spDeg
      rw [zero_toFinsupp]
      simp
    intro g hg h0
    let m := g.natDegree
    let N := m * spDeg d
    have hcoeff := congrArg (fun u : SkewPoly K => u.toFinsupp N) h0
    rw [Polynomial.eval₂_eq_sum_range, toFinsupp_finsetSum, Finsupp.finsetSum_apply,
      zero_toFinsupp, Finsupp.zero_apply] at hcoeff
    have hsum : (∑ k ∈ Finset.range (m + 1),
        ((Int.castRingHom (SkewPoly K)) (g.coeff k) * d ^ k).toFinsupp N) =
        Polynomial.C (g.coeff m : K) * (d ^ m).toFinsupp N := by
      rw [Finset.sum_eq_single m]
      · exact intCast_mul_toFinsupp (g.coeff m) (d ^ m) N
      · intro k hk hkm
        have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkm
        rw [intCast_mul_toFinsupp]
        have hdk_deg : spDeg (d ^ k) = k * spDeg d := (sp_pow_deg hd_ne k).2
        have hltN : spDeg (d ^ k) < N := by
          rw [hdk_deg]
          exact Nat.mul_lt_mul_of_pos_right hlt hd_pos
        rw [coeff_eq_zero_of_gt_spDeg hltN, mul_zero]
      · intro hm_not; exact (hm_not (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
    rw [hsum] at hcoeff
    have hlc_ne : (g.coeff m : K) ≠ 0 := by
      intro hc0
      have hgz : g.coeff m = 0 := Int.cast_injective (hc0.trans (Int.cast_zero).symm)
      exact Polynomial.leadingCoeff_ne_zero.mpr hg hgz
    have hC_ne : Polynomial.C (g.coeff m : K) ≠ 0 := fun h =>
      hlc_ne (Polynomial.C_injective (h.trans (map_zero _).symm))
    have hdm_ne : (d ^ m).toFinsupp N ≠ 0 := by
      obtain ⟨hpow_ne, hpow_deg⟩ := sp_pow_deg hd_ne m
      dsimp only [N]
      rw [← hpow_deg]
      exact leading_ne_zero hpow_ne
    exact mul_ne_zero hC_ne hdm_ne hcoeff

/-! ### Step 6: Formula transfer between `UltraField` and `SkewPoly UltraField` -/

private def atoms : Formula → Finset (Polynomial ℤ)
  | .falsum => ∅
  | .vanishes g => {g}
  | .implies l r => atoms l ∪ atoms r
  | .forallX b => atoms b

private lemma transfer_formula {R₁ R₂ : Type} [Ring R₁] [Ring R₂] (S : Finset (Polynomial ℤ))
    (h12 : ∀ x : R₁, ∃ y : R₂, ∀ g ∈ S,
      g.eval₂ (Int.castRingHom R₁) x = 0 ↔ g.eval₂ (Int.castRingHom R₂) y = 0)
    (h21 : ∀ y : R₂, ∃ x : R₁, ∀ g ∈ S,
      g.eval₂ (Int.castRingHom R₁) x = 0 ↔ g.eval₂ (Int.castRingHom R₂) y = 0) :
    ∀ (φ : Formula), atoms φ ⊆ S →
      ∀ (x : R₁) (y : R₂),
        (∀ g ∈ S, g.eval₂ (Int.castRingHom R₁) x = 0 ↔ g.eval₂ (Int.castRingHom R₂) y = 0) →
        (φ.Holds x ↔ φ.Holds y)
  | .falsum, _, _, _, _ => Iff.rfl
  | .vanishes g, hsub, x, y, hxy => by
    exact hxy g (hsub (Finset.mem_singleton_self g))
  | .implies l r, hsub, x, y, hxy => by
    simp only [Formula.Holds]
    have hl := transfer_formula S h12 h21 l
      (Finset.Subset.trans Finset.subset_union_left hsub) x y hxy
    have hr := transfer_formula S h12 h21 r
      (Finset.Subset.trans Finset.subset_union_right hsub) x y hxy
    exact imp_congr hl hr
  | .forallX b, hsub, _, _, _ => by
    simp only [Formula.Holds]
    constructor
    · intro hx y'
      obtain ⟨x', hx'y'⟩ := h21 y'
      exact (transfer_formula S h12 h21 b hsub x' y' hx'y').mp (hx x')
    · intro hy x'
      obtain ⟨y', hx'y'⟩ := h12 x'
      exact (transfer_formula S h12 h21 b hsub x' y' hx'y').mpr (hy y')

private lemma eval₂_constHom_iff (g : Polynomial ℤ) (c : UltraField) :
    g.eval₂ (Int.castRingHom UltraField) c = 0 ↔
      g.eval₂ (Int.castRingHom (SkewPoly UltraField)) (constHom UltraField c) = 0 := by
  have hhom : g.eval₂ (Int.castRingHom (SkewPoly UltraField)) (constHom UltraField c) =
      constHom UltraField (g.eval₂ (Int.castRingHom UltraField) c) := by
    rw [Polynomial.hom_eval₂,
      RingHom.eq_intCast' ((constHom UltraField).comp (Int.castRingHom UltraField))]
  rw [hhom]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact constHom_injective UltraField (h.trans (map_zero _).symm)

private lemma refutation :
    ¬ (∃ p : Sentence, ForcesCommutativity p ∧
      ∀ q : Sentence, ForcesCommutativity q → ImpliesInRings q p) := by
  rintro ⟨p, hp_comm, hp_weak⟩
  have hp_zmod : ∀ i : Primes, p.val.Holds (0 : ZMod i.1) := fun i => by
    have hne : NeZero i.1 := ⟨i.2.ne_zero⟩
    exact hp_weak (finSentence i.1) (finSentence_forcesComm i.1) (ZMod i.1)
      (@finSentence_holds_zmod i.1 hne)
  have hp_ultra : p.val.Holds (0 : UltraField) := by
    have h0 : Ideal.Quotient.mk ultraIdeal (0 : ProdRing) = 0 := map_zero _
    rw [← h0, los_formula]
    exact Filter.Eventually.of_forall hp_zmod
  let S := atoms p.val
  obtain ⟨α, hα⟩ := exists_avoiding_ultraField S
  have h12 : ∀ x : UltraField, ∃ y : SkewPoly UltraField, ∀ g ∈ S,
      g.eval₂ (Int.castRingHom UltraField) x = 0 ↔
        g.eval₂ (Int.castRingHom (SkewPoly UltraField)) y = 0 :=
    fun x => ⟨constHom UltraField x, fun g _ => eval₂_constHom_iff g x⟩
  have h21 : ∀ y : SkewPoly UltraField, ∃ x : UltraField, ∀ g ∈ S,
      g.eval₂ (Int.castRingHom UltraField) x = 0 ↔
        g.eval₂ (Int.castRingHom (SkewPoly UltraField)) y = 0 := by
    intro y
    rcases skewPoly_dichotomy y with ⟨c, rfl⟩ | htr
    · exact ⟨c, fun g _ => eval₂_constHom_iff g c⟩
    · refine ⟨α, fun g hg => ?_⟩
      by_cases hg0 : g = 0
      · subst hg0; simp
      · exact ⟨fun h => (hα g hg hg0 h).elim, fun h => (htr g hg0 h).elim⟩
  have h00 : ∀ g ∈ S, g.eval₂ (Int.castRingHom UltraField) 0 = 0 ↔
      g.eval₂ (Int.castRingHom (SkewPoly UltraField)) 0 = 0 := by
    intro g _
    simpa [map_zero] using eval₂_constHom_iff g 0
  have hp_skew : p.val.Holds (0 : SkewPoly UltraField) :=
    (transfer_formula S h12 h21 p.val (Finset.Subset.refl S) 0 0 h00).mp hp_ultra
  exact skewPoly_not_comm UltraField (hp_comm (SkewPoly UltraField) hp_skew)

end

end OMA.S_mo_499500_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) :=
  OMA.S_mo_499500_Proof.refutation
