import MinimumQuarticSquarePart
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology
noncomputable section

theorem primitive_hits_unbounded {P:ℕ→ℕ→Prop} {u:ℝ} (pos:0<u)
    (lim:Tendsto (conditionalFraction P) atTop (𝓝 u)) (K:ℕ):
    ∃x y:ℕ,0<x ∧ 0<y ∧ x.Coprime y ∧ P x y ∧ K < max x y:=by
  let pop:=fun H:ℕ=>(Nat.card (Census H primitivePositive):ℝ)
  have inf:Tendsto pop atTop atTop:=by
    apply tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop : Tendsto (fun H:ℕ=>(H:ℝ)) atTop atTop)
    filter_upwards [eventually_ge_atTop 4] with H high
    have hr:(4:ℝ)≤H:=by exact_mod_cast high
    dsimp [pop];nlinarith only [primitive_box_lower H,mul_nonneg (show 0≤(H:ℝ) by positivity) (sub_nonneg.mpr hr)]
  have count:Tendsto (fun H:ℕ=>(Nat.card (Census H (shiftedHit P)):ℝ)) atTop atTop:=by
    apply (lim.pos_mul_atTop pos inf).congr'
    filter_upwards [inf.eventually_gt_atTop 0] with H hp
    change _/pop H*pop H=_
    exact div_mul_cancel₀ _ hp.ne'
  obtain ⟨H,big⟩:=(count.eventually_gt_atTop ((K:ℝ)^2)).exists
  by_contra! bounded
  have size (z:Census H (shiftedHit P)):max (z.val.1.val+1) (z.val.2.val+1) ≤ K:=
    bounded _ _ (Nat.succ_pos _) (Nat.succ_pos _) z.property.1 z.property.2
  let put:Census H (shiftedHit P)→Fin K × Fin K:=fun z=>
    (⟨z.val.1.val,(max_le_iff.mp (size z)).1⟩,⟨z.val.2.val,(max_le_iff.mp (size z)).2⟩)
  have inj:Function.Injective put:=by
    intro a b e
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact congrArg (fun z:Fin K × Fin K=>z.1.val) e
    · exact congrArg (fun z:Fin K × Fin K=>z.2.val) e
  have cap:=Nat.card_le_card_of_injective put inj
  rw [Nat.card_prod,Nat.card_fin,←sq] at cap
  exact (not_lt_of_ge cap) (by exact_mod_cast big)

theorem unbounded_squarefree_multipliers (B:ℕ):
    ∃x y t:ℕ,0<x ∧ 0<y ∧ x.Coprime y ∧ B<t ∧ Squarefree t ∧ minimum.Coprime t ∧ x^4+y^4=minimum*t:=by
  have D:0<quarticSquarefreeDensity:=(by norm_num : (0:ℝ)<3/4).trans_le square_density_lower
  obtain ⟨x,y,xp,yp,co,hit,large⟩:=primitive_hits_unbounded (mul_pos (by norm_num) D) prescribed_minimum_density (minimum*B)
  obtain ⟨t,eq,rel,free⟩:=(minimum_squarepart_iff x y).mp hit
  have a:x≤x^4:=(by simpa using Nat.pow_le_pow_right xp (by decide : 1 ≤ 4))
  have b:y≤y^4:=(by simpa using Nat.pow_le_pow_right yp (by decide : 1 ≤ 4))
  have cap:max x y ≤ minimum*t:=by rw [←eq];exact max_le (by omega) (by omega)
  exact ⟨x,y,t,xp,yp,co,by by_contra! small;exact large.not_ge (cap.trans (Nat.mul_le_mul_left _ small)),free,rel,eq⟩

#print axioms primitive_hits_unbounded
#print axioms unbounded_squarefree_multipliers
end
end PowerfulEuclid.EqualityCase

