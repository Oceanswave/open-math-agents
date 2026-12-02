import OMAStatements.S_arxiv_2405_11725
import Mathlib

/-!
# Proof of arXiv:2405.11725 (Proposition 3.4): `ker (ψ n) = ker (ψ (2 * n))` for odd `n ≥ 3`

For odd `n ≥ 3`, we define two group homomorphisms out of `DihedralGroup (2 * n)`:
* `π₁ : DihedralGroup (2 * n) →* DihedralGroup n`, reducing the index modulo `n`;
* `π₂ : DihedralGroup (2 * n) →* Multiplicative (ZMod 2)`, sending both `r k` and `sr k` to the
  parity `k mod 2` (a homomorphism since `j - i = i + j` in `ZMod 2`).

Since `Nat.Coprime 2 n`, an element `g : DihedralGroup (2 * n)` is `1` iff `π₁ g = 1` and
`π₂ g = 1`. On generators of `FreeGroup (Fin 2)`, applying `π₁` to `ψF (2 * n)` gives `ψF n`,
while the three components of `π₂ ∘ ψF (2 * n)` equal `s₁ * s₂`, `s₁`, and `s₁`, where `s₁, s₂`
are the orientation homomorphisms (`r _ ↦ 0, sr _ ↦ 1`) on the first two components of `ψF n`.
Hence `ψF n w = 1 ↔ ψF (2 * n) w = 1`, which gives `(ψ n).ker = (ψ (2 * n)).ker`.
-/

-- Credit: @Oceanswave

open OMA.S_arxiv_2405_11725

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := by
  intro n hn hodd
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  let cN : ZMod (2 * n) →+* ZMod n := ZMod.castHom (dvd_mul_left n 2) (ZMod n)
  let c2 : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
  let π₁ : DihedralGroup (2 * n) →* DihedralGroup n :=
    { toFun := fun g => match g with
        | .r i => .r (cN i)
        | .sr i => .sr (cN i)
      map_one' := by
        change DihedralGroup.r (cN 0) = DihedralGroup.r 0
        rw [map_zero]
      map_mul' := by
        rintro (i | i) (j | j)
        · change DihedralGroup.r (cN (i + j)) = DihedralGroup.r (cN i + cN j)
          rw [map_add]
        · change DihedralGroup.sr (cN (j - i)) = DihedralGroup.sr (cN j - cN i)
          rw [map_sub]
        · change DihedralGroup.sr (cN (i + j)) = DihedralGroup.sr (cN i + cN j)
          rw [map_add]
        · change DihedralGroup.r (cN (j - i)) = DihedralGroup.r (cN j - cN i)
          rw [map_sub] }
  have hz2sub : ∀ x y : ZMod 2, y - x = x + y := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  let π₂ : DihedralGroup (2 * n) →* Multiplicative (ZMod 2) :=
    { toFun := fun g => match g with
        | .r i => Multiplicative.ofAdd (c2 i)
        | .sr i => Multiplicative.ofAdd (c2 i)
      map_one' := by
        change Multiplicative.ofAdd (c2 0) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := by
        rintro (i | i) (j | j)
        · change Multiplicative.ofAdd (c2 (i + j)) =
              Multiplicative.ofAdd (c2 i) * Multiplicative.ofAdd (c2 j)
          rw [map_add, ofAdd_add]
        · change Multiplicative.ofAdd (c2 (j - i)) =
              Multiplicative.ofAdd (c2 i) * Multiplicative.ofAdd (c2 j)
          rw [map_sub, hz2sub, ofAdd_add]
        · change Multiplicative.ofAdd (c2 (i + j)) =
              Multiplicative.ofAdd (c2 i) * Multiplicative.ofAdd (c2 j)
          rw [map_add, ofAdd_add]
        · change Multiplicative.ofAdd (c2 (j - i)) =
              Multiplicative.ofAdd (c2 i) * Multiplicative.ofAdd (c2 j)
          rw [map_sub, hz2sub, ofAdd_add] }
  let sgn : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun := fun g => match g with
        | .r _ => Multiplicative.ofAdd (0 : ZMod 2)
        | .sr _ => Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by
        change Multiplicative.ofAdd (0 : ZMod 2) = 1
        exact ofAdd_zero
      map_mul' := by
        rintro (i | i) (j | j)
        · change Multiplicative.ofAdd (0 : ZMod 2) =
              Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (0 : ZMod 2)
          rw [← ofAdd_add]; rfl
        · change Multiplicative.ofAdd (1 : ZMod 2) =
              Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          rw [← ofAdd_add, zero_add]
        · change Multiplicative.ofAdd (1 : ZMod 2) =
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (0 : ZMod 2)
          rw [← ofAdd_add, add_zero]
        · change Multiplicative.ofAdd (0 : ZMod 2) =
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          rw [← ofAdd_add]
          have h20 : (1 + 1 : ZMod 2) = 0 := by decide
          rw [h20] }
  have hcrt : ∀ g : DihedralGroup (2 * n), π₁ g = 1 → π₂ g = 1 → g = 1 := by
    intro g h1 h2
    cases g with
    | sr k =>
      change DihedralGroup.sr (cN k) = DihedralGroup.r 0 at h1
      cases h1
    | r k =>
      change DihedralGroup.r (cN k) = DihedralGroup.r 0 at h1
      have hkN : cN k = 0 := DihedralGroup.r.inj h1
      have hk2 : c2 k = 0 := by
        change Multiplicative.ofAdd (c2 k) = 1 at h2
        simpa [toAdd_one] using congrArg Multiplicative.toAdd h2
      have hvalN : (k.val : ZMod n) = 0 := by
        calc (k.val : ZMod n) = cN (k.val : ZMod (2 * n)) := (map_natCast cN k.val).symm
          _ = cN k := by rw [ZMod.natCast_zmod_val]
          _ = 0 := hkN
      have hval2 : (k.val : ZMod 2) = 0 := by
        calc (k.val : ZMod 2) = c2 (k.val : ZMod (2 * n)) := (map_natCast c2 k.val).symm
          _ = c2 k := by rw [ZMod.natCast_zmod_val]
          _ = 0 := hk2
      have hdvdN : n ∣ k.val := (ZMod.natCast_eq_zero_iff k.val n).mp hvalN
      have hdvd2 : 2 ∣ k.val := (ZMod.natCast_eq_zero_iff k.val 2).mp hval2
      have hdvd2n : 2 * n ∣ k.val :=
        (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd hdvd2 hdvdN
      have hk0 : k = 0 := by
        rw [← ZMod.natCast_zmod_val k]
        exact (ZMod.natCast_eq_zero_iff k.val (2 * n)).mpr hdvd2n
      rw [hk0]
      rfl
  let P1 : DihedralGroup (2 * n) × DihedralGroup (2 * n) × DihedralGroup (2 * n) →*
      DihedralGroup n × DihedralGroup n × DihedralGroup n :=
    { toFun := fun t => (π₁ t.1, π₁ t.2.1, π₁ t.2.2)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hψF0 : ∀ m, ψF m (FreeGroup.of (0 : Fin 2)) =
      (DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 0) := by
    intro m
    simp [ψF]
  have hψF1 : ∀ m, ψF m (FreeGroup.of (1 : Fin 2)) =
      (DihedralGroup.r 1 * DihedralGroup.sr 0, DihedralGroup.r 1,
        DihedralGroup.r 1 * DihedralGroup.sr 0) := by
    intro m
    simp [ψF]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> decide
  have hP1 : P1.comp (ψF (2 * n)) = ψF n := by
    apply FreeGroup.ext_hom
    intro i
    change P1 (ψF (2 * n) (FreeGroup.of i)) = ψF n (FreeGroup.of i)
    rcases hfin2 i with rfl | rfl
    · rw [hψF0, hψF0]
      change (DihedralGroup.r (cN 1), DihedralGroup.sr (cN 0), DihedralGroup.sr (cN 0)) =
          (DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 0)
      simp only [map_one, map_zero]
    · rw [hψF1, hψF1]
      change (π₁ (DihedralGroup.r 1 * DihedralGroup.sr 0), π₁ (DihedralGroup.r 1),
          π₁ (DihedralGroup.r 1 * DihedralGroup.sr 0)) =
          (DihedralGroup.r 1 * DihedralGroup.sr 0, DihedralGroup.r 1,
            DihedralGroup.r 1 * DihedralGroup.sr 0)
      simp only [map_mul]
      change (DihedralGroup.r (cN 1) * DihedralGroup.sr (cN 0), DihedralGroup.r (cN 1),
          DihedralGroup.r (cN 1) * DihedralGroup.sr (cN 0)) = _
      simp only [map_one, map_zero]
  let s₁ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    sgn.comp ((MonoidHom.fst _ _).comp (ψF n))
  let s₂ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    sgn.comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (ψF n)))
  let s12 : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun w => s₁ w * s₂ w
      map_one' := by simp [s₁, s₂]
      map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
  let φ₁ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    π₂.comp ((MonoidHom.fst _ _).comp (ψF (2 * n)))
  let φ₂ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    π₂.comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (ψF (2 * n))))
  let φ₃ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    π₂.comp ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (ψF (2 * n))))
  have hφ1 : φ₁ = s12 := by
    apply FreeGroup.ext_hom
    intro i
    change π₂ (ψF (2 * n) (FreeGroup.of i)).1 =
      sgn (ψF n (FreeGroup.of i)).1 * sgn (ψF n (FreeGroup.of i)).2.1
    rcases hfin2 i with rfl | rfl
    · rw [hψF0, hψF0]
      change Multiplicative.ofAdd (c2 1) =
          Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
      rw [map_one, ← ofAdd_add, zero_add]
    · rw [hψF1, hψF1]
      simp only [map_mul]
      change Multiplicative.ofAdd (c2 1) * Multiplicative.ofAdd (c2 0) =
          (Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) *
            Multiplicative.ofAdd (0 : ZMod 2)
      rw [map_one, map_zero, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add, add_zero, zero_add, add_zero]
  have hφ2 : φ₂ = s₁ := by
    apply FreeGroup.ext_hom
    intro i
    change π₂ (ψF (2 * n) (FreeGroup.of i)).2.1 = sgn (ψF n (FreeGroup.of i)).1
    rcases hfin2 i with rfl | rfl
    · rw [hψF0, hψF0]
      change Multiplicative.ofAdd (c2 0) = Multiplicative.ofAdd (0 : ZMod 2)
      rw [map_zero]
    · rw [hψF1, hψF1]
      rw [map_mul]
      change Multiplicative.ofAdd (c2 1) =
          Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
      rw [map_one, ← ofAdd_add, zero_add]
  have hφ3 : φ₃ = s₁ := by
    apply FreeGroup.ext_hom
    intro i
    change π₂ (ψF (2 * n) (FreeGroup.of i)).2.2 = sgn (ψF n (FreeGroup.of i)).1
    rcases hfin2 i with rfl | rfl
    · rw [hψF0, hψF0]
      change Multiplicative.ofAdd (c2 0) = Multiplicative.ofAdd (0 : ZMod 2)
      rw [map_zero]
    · rw [hψF1, hψF1]
      simp only [map_mul]
      change Multiplicative.ofAdd (c2 1) * Multiplicative.ofAdd (c2 0) =
          Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
      rw [map_one, map_zero, ← ofAdd_add, ← ofAdd_add, add_zero, zero_add]
  ext x
  simp only [MonoidHom.mem_ker, ψ, MonoidHom.comp_apply]
  constructor
  · intro hx
    change ψF n x.1 = 1 at hx
    have hP1x : P1 (ψF (2 * n) x.1) = 1 := by
      have h := congrArg (fun f : FreeGroup (Fin 2) →* _ => f x.1) hP1
      change P1 (ψF (2 * n) x.1) = ψF n x.1 at h
      rw [h, hx]
    have hs1 : s₁ x.1 = 1 := by
      change sgn (ψF n x.1).1 = 1
      rw [hx]
      exact map_one sgn
    have hs2 : s₂ x.1 = 1 := by
      change sgn (ψF n x.1).2.1 = 1
      rw [hx]
      exact map_one sgn
    have h1_1 : π₁ (ψF (2 * n) x.1).1 = 1 := congrArg Prod.fst hP1x
    have h1_2 : π₁ (ψF (2 * n) x.1).2.1 = 1 := congrArg (fun t => t.2.1) hP1x
    have h1_3 : π₁ (ψF (2 * n) x.1).2.2 = 1 := congrArg (fun t => t.2.2) hP1x
    have h2_1 : π₂ (ψF (2 * n) x.1).1 = 1 := by
      have := congrArg (fun f : FreeGroup (Fin 2) →* _ => f x.1) hφ1
      change π₂ (ψF (2 * n) x.1).1 = s₁ x.1 * s₂ x.1 at this
      rw [this, hs1, hs2, mul_one]
    have h2_2 : π₂ (ψF (2 * n) x.1).2.1 = 1 := by
      have := congrArg (fun f : FreeGroup (Fin 2) →* _ => f x.1) hφ2
      change π₂ (ψF (2 * n) x.1).2.1 = s₁ x.1 at this
      rw [this, hs1]
    have h2_3 : π₂ (ψF (2 * n) x.1).2.2 = 1 := by
      have := congrArg (fun f : FreeGroup (Fin 2) →* _ => f x.1) hφ3
      change π₂ (ψF (2 * n) x.1).2.2 = s₁ x.1 at this
      rw [this, hs1]
    exact Prod.ext (hcrt _ h1_1 h2_1) (Prod.ext (hcrt _ h1_2 h2_2) (hcrt _ h1_3 h2_3))
  · intro hx
    change ψF (2 * n) x.1 = 1 at hx
    have := congrArg (fun f : FreeGroup (Fin 2) →* _ => f x.1) hP1
    change P1 (ψF (2 * n) x.1) = ψF n x.1 at this
    change ψF n x.1 = 1
    rw [← this, hx, map_one]
