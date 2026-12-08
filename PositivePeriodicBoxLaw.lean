import QuarticGcdTail
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

def posShift (P:ℕ→ℕ→Prop) (x y:ℕ):Prop:=P (x+1) (y+1)

theorem shifted_stable {M:ℕ} {P:ℕ→ℕ→Prop} (stable:Stable M P):Stable M (posShift P):=by
  intro x y a b h j
  exact stable (h.add_right 1) (j.add_right 1)

theorem shifted_census {M:ℕ} {P:ℕ→ℕ→Prop} (mp:0<M) (stable:Stable M P):
    Nat.card (Census M (posShift P))=Nat.card (Census M P):=by
  letI : NeZero M:=⟨mp.ne'⟩
  let E:Fin M ≃ Fin M:=Equiv.addRight 1
  have modEq (i:Fin M):i.val+1≡(E i).val [MOD M]:=by
    change (i.val+1)%M=(((i:Fin M)+1).val)%M
    rw [Fin.val_add,Fin.val_one',Nat.mod_mod,Nat.add_mod_mod]
  apply Nat.card_congr ((E.prodCongr E).subtypeEquiv (p:=fun z=>posShift P z.1.val z.2.val) (q:=fun z=>P z.1.val z.2.val) ?_)
  intro z;exact stable (modEq z.1) (modEq z.2)

theorem positive_periodic_box_limit {M:ℕ} {P:ℕ→ℕ→Prop} (mp:0<M) (stable:Stable M P):
    Tendsto (pairFraction (posShift P)) atTop (𝓝 (pairFraction P M)):=by
  have eq:pairFraction (posShift P) M=pairFraction P M:=by unfold pairFraction;rw [shifted_census mp stable]
  exact eq ▸ periodic_box_limit mp (shifted_stable stable)

theorem positive_clean_limit (s:List (ℕ × Option Bool)) (nd:(s.map Prod.fst).Nodup)
    (prime:∀p∈s.map Prod.fst,p.Prime) (split:∀p b,(p,some b)∈s → splitPrime p):
    Tendsto (pairFraction (posShift (cleanPattern s))) atTop
      (𝓝 (((s.map (fun z=>filterMass z.1 z.2)).prod:ℝ)/(sieveMod (s.map Prod.fst):ℝ)^2)):=by
  have lim:=positive_periodic_box_limit (prime_product_positive _ prime) (clean_pattern_stable s)
  unfold pairFraction at lim ⊢
  rwa [primitive_pattern_census s nd prime split] at lim

#print axioms shifted_census
#print axioms positive_clean_limit
end PowerfulEuclid.EqualityCase

