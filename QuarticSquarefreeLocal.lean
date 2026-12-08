import CoprimePatternProduct
import QuarticSquareTailLimit
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

theorem primitive_rate_complement {M:ℕ} (mp:0<M) (P:ℕ→ℕ→Prop):
    primitiveResidueRate M (fun x y=>¬P x y)=1-primitiveResidueRate M P:=by
  classical
  let S:=Census M (primitiveMod M)
  let R:=fun z:S=>P z.val.1.val z.val.2.val
  let pos:Subtype R ≃ Census M (fun x y=>primitiveMod M x y ∧ P x y):={
    toFun:=fun z=>⟨z.val.val,z.val.property,z.property⟩
    invFun:=fun z=>⟨⟨z.val,z.property.1⟩,z.property.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  let neg:{z:S // ¬R z} ≃ Census M (fun x y=>primitiveMod M x y ∧ ¬P x y):={
    toFun:=fun z=>⟨z.val.val,z.val.property,z.property⟩
    invFun:=fun z=>⟨⟨z.val,z.property.1⟩,z.property.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have cnt:=Nat.card_congr (Equiv.sumCompl R)
  rw [Nat.card_sum,Nat.card_congr pos,Nat.card_congr neg] at cnt
  have sp:(Nat.card S:ℝ)≠0:=by exact_mod_cast (primitive_mod_nonempty mp).ne'
  unfold primitiveResidueRate
  rw [eq_sub_iff_add_eq,←add_div]
  apply (div_eq_iff sp).mpr
  rw [one_mul]
  exact_mod_cast (show Nat.card (Census M (fun x y=>primitiveMod M x y ∧ ¬P x y))+
    Nat.card (Census M (fun x y=>primitiveMod M x y ∧ P x y))=Nat.card S by omega)

def squareLocalFactor (p:ℕ):ℝ:=if p%8=1 then 1-4/((p:ℝ)*(p+1)) else 1
def squareAvoid (p x y:ℕ):Prop:=¬p^2∣x^4+y^4

theorem square_avoid_stable (p:ℕ):Stable (p^2) (squareAvoid p):=
  fun h j=>not_congr (((h.pow 4).add (j.pow 4)).dvd_iff (dvd_refl _))

set_option maxHeartbeats 1000000 in
theorem local_squarefree_factor {p:ℕ} (hp:p.Prime):
    primitiveResidueRate (p^2) (squareAvoid p)=squareLocalFactor p:=by
  unfold squareAvoid
  rw [primitive_rate_complement (M:=p^2) (pow_pos hp.pos _) (fun x y=>p^2∣x^4+y^4)]
  change 1-divisibleRate (p^2)=squareLocalFactor p
  have h:divisibleRate (p^2)=(rootNumber p 2:ℝ)/((p:ℝ)*(p+1)):=by
    simpa only [Nat.reduceAdd,pow_one] using power_divisible_rate hp 1
  rw [h]
  by_cases two:p=2
  · subst p;norm_num [squareLocalFactor,rootNumber]
  · by_cases split:p%8=1 <;> simp [squareLocalFactor,rootNumber,two,split]

def avoidSquares:List ℕ→ℕ→ℕ→Prop
  | [],_,_=>True
  | p::s,x,y=>squareAvoid p x y ∧ avoidSquares s x y

theorem avoid_squares_stable (s:List ℕ):Stable (sieveMod s) (avoidSquares s):=by
  induction s with
  | nil=>intro x y u v eq eq';rfl
  | cons p s ih=>exact stable_and (square_avoid_stable p) ih

theorem finite_squarefree_product (s:List ℕ) (nd:s.Nodup) (pr:∀p∈s,p.Prime):
    primitiveResidueRate (sieveMod s) (avoidSquares s)=(s.map squareLocalFactor).prod:=by
  induction s with
  | nil=>
    have eq:(fun x y=>primitiveMod 1 x y ∧ avoidSquares [] x y)=primitiveMod 1:=by funext x y;simp [avoidSquares]
    change primitiveResidueRate 1 (avoidSquares [])=1
    unfold primitiveResidueRate;rw [eq,div_self]
    exact_mod_cast (primitive_mod_nonempty (M:=1) (by decide)).ne'
  | cons p s ih=>
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    have hp:=pr _ List.mem_cons_self
    have hs:∀q∈s,q.Prime:=fun q h=>pr q (List.mem_cons_of_mem _ h)
    change primitiveResidueRate (p^2*sieveMod s) (fun x y=>squareAvoid p x y ∧ avoidSquares s x y)=
      squareLocalFactor p*(s.map squareLocalFactor).prod
    rw [primitive_rate_product (pow_pos hp.pos _) (prime_product_positive _ hs) (prime_product_coprime hp abs hs)
      (square_avoid_stable p) (avoid_squares_stable s),local_squarefree_factor hp,ih tail hs]

#print axioms primitive_rate_complement
#print axioms local_squarefree_factor
#print axioms finite_squarefree_product
end
end PowerfulEuclid.EqualityCase

