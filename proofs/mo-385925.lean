import OMAStatements.S_mo_385925
import Mathlib

-- Credit: @Oceanswave

/-!
# Two-step nilpotent Lie algebra and its associated graded Lie algebra (MO 385925)

For a two-step nilpotent Lie algebra `L` over a field `k` with commutator ideal `D`,
the quotient map `D.mkQ : L →ₗ[k] L ⧸ D` admits a `k`-linear section `s`, inducing a linear
isomorphism `e : L ≃ₗ[k] (L ⧸ D) × D`, `x ↦ (D.mkQ x, x - s (D.mkQ x))`.
Because `⁅u, d⁆ = 0` for all `d ∈ D`, every bracket `⁅x, y⁆` lies in `D` and equals
`⁅s (D.mkQ x), s (D.mkQ y)⁆`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ hnil
  dsimp only
  let D := OMA.S_mo_385925.commutators k L
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective D.range_mkQ
  have hs' : ∀ q, D.mkQ (s q) = q := LinearMap.congr_fun hs
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := fun x =>
    (Submodule.Quotient.mk_eq_zero D).mp <| by
      change D.mkQ (x - s (D.mkQ x)) = 0
      rw [map_sub, hs', sub_self]
  let e : L ≃ₗ[k] ((L ⧸ D) × D) :=
    { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hmem x⟩)
      map_add' := fun x y => by
        refine Prod.ext (map_add D.mkQ x y) (Subtype.ext ?_)
        change (x + y) - s (D.mkQ (x + y)) = (x - s (D.mkQ x)) + (y - s (D.mkQ y))
        rw [map_add, map_add]; abel
      map_smul' := fun c x => by
        refine Prod.ext (map_smul D.mkQ c x) (Subtype.ext ?_)
        change c • x - s (D.mkQ (c • x)) = c • (x - s (D.mkQ x))
        rw [map_smul, map_smul, smul_sub]
      invFun := fun p => s p.1 + p.2.1
      left_inv := fun x => by
        change s (D.mkQ x) + (x - s (D.mkQ x)) = x; abel
      right_inv := fun ⟨q, ⟨d, hd⟩⟩ => by
        have hd0 : D.mkQ d = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change D.mkQ (s q + d) = q
          rw [map_add, hs', hd0, add_zero]
        · change (s q + d) - s (D.mkQ (s q + d)) = d
          rw [map_add, hs', hd0, add_zero]; abel }
  have hD_right : ∀ u : L, ∀ d ∈ D, ⁅u, d⁆ = 0 := fun u d hd => by
    refine Submodule.span_induction (p := fun d _ => ⁅u, d⁆ = 0) ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨⟨y, z⟩, rfl⟩; exact hnil u y z
    · exact lie_zero u
    · intro a b _ _ ha hb; rw [lie_add, ha, hb, add_zero]
    · intro c a _ ha; rw [lie_smul, ha, smul_zero]
  have hD_left : ∀ d ∈ D, ∀ u : L, ⁅d, u⁆ = 0 := fun d hd u => by
    rw [← lie_skew, hD_right u d hd, neg_zero]
  refine ⟨s, e, hs', fun _ => rfl, fun x y => ?_⟩
  have hxyD : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x, y), rfl⟩
  have hxy0 : D.mkQ ⁅x, y⁆ = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
  refine ⟨hxy0, ?_⟩
  change ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
  rw [hxy0, map_zero, sub_zero]
  have hx : x = s (D.mkQ x) + (x - s (D.mkQ x)) := by abel
  have hy : y = s (D.mkQ y) + (y - s (D.mkQ y)) := by abel
  conv_lhs => rw [hx, hy]
  rw [add_lie, lie_add, hD_right _ _ (hmem y), hD_left _ (hmem x), add_zero, add_zero]
