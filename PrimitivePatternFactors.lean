import PrimitiveSieveApproximation
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

def bare (s:List ℕ):List (ℕ × Option Bool):=s.map (fun p=>(p,none))
def specified (s:List (ℕ × Bool)):List (ℕ × Option Bool):=s.map (fun z=>(z.1,some z.2))
noncomputable def primitivePatternRate (s:List (ℕ × Bool)):ℝ:=
  (s.map (fun z=>(filterMass z.1 (some z.2):ℝ)/(unitMass z.1:ℝ))).prod

theorem bare_keys (s:List ℕ):(bare s).map Prod.fst=s:=by simp [bare,List.map_map,Function.comp_def]
theorem specified_keys (s:List (ℕ × Bool)):(specified s).map Prod.fst=s.map Prod.fst:=by simp [specified,List.map_map,Function.comp_def]

theorem bare_clean (s:List ℕ) (x y:ℕ):cleanPattern (bare s) x y ↔ ∀p∈s,primitiveAt p x y:=by
  induction s with
  | nil=>simp [cleanPattern,bare]
  | cons p s ih=>
    change primitiveAt p x y ∧ cleanPattern (bare s) x y ↔ ∀q∈p::s,primitiveAt q x y
    rw [List.forall_mem_cons,ih]

theorem specified_clean (s:List (ℕ × Bool)) (x y:ℕ):cleanPattern (specified s) x y ↔
    (∀p∈s.map Prod.fst,primitiveAt p x y) ∧ matchesPattern s x y:=by
  induction s with
  | nil=>simp [cleanPattern,specified,matchesPattern]
  | cons z s ih=>
    rcases z with ⟨p,b⟩
    change (primitiveAt p x y ∧ taggedSingleton p b x y) ∧ cleanPattern (specified s) x y ↔ _
    rw [ih];simp [matchesPattern,List.forall_mem_cons,and_assoc,and_left_comm,and_comm]

theorem clean_append (s t:List (ℕ × Option Bool)) (x y:ℕ):cleanPattern (s++t) x y ↔ cleanPattern s x y ∧ cleanPattern t x y:=by
  induction s with
  | nil=>simp [cleanPattern]
  | cons a s ih=>rcases a with ⟨p,b⟩;simp [cleanPattern,ih,and_assoc]

theorem unit_mass_pos {p:ℕ} (hp:p.Prime):0 < unitMass p:=by
  have large:p^2>1:=one_lt_pow₀ hp.one_lt (by decide)
  have gt:p^2*1<p^2*p^2:=Nat.mul_lt_mul_of_pos_left large (pow_pos hp.pos 2)
  unfold unitMass;rw [show p^4=p^2*p^2 by ring];omega

theorem filter_mass_le {p:ℕ} (hp:splitPrime p) (b:Bool):filterMass p (some b)≤unitMass p:=by
  let inc:Census (p^2) (primitiveTagged p b)→Census (p^2) (primitiveAt p):=fun z=>⟨z.val,z.property.1⟩
  have inj:Function.Injective inc:=fun _ _ eq=>Subtype.ext (congrArg (fun z:Census (p^2) (primitiveAt p)=>z.val) eq)
  have h:=Nat.card_le_card_of_injective inc inj
  rwa [primitive_tagged_count hp b,local_primitive_card hp.1.pos] at h

theorem rate_bounds (s:List (ℕ × Bool)) (hs:∀p∈s.map Prod.fst,splitPrime p):
    0≤primitivePatternRate s ∧ primitivePatternRate s≤1:=by
  induction s with
  | nil=>norm_num [primitivePatternRate]
  | cons v s ih=>
    rcases v with ⟨p,b⟩
    have hp:=hs _ List.mem_cons_self
    obtain ⟨lo,hi⟩:=ih (fun q h=>hs _ (List.mem_cons_of_mem _ h))
    have pos:0<(unitMass p:ℝ):=by exact_mod_cast unit_mass_pos hp.1
    have bound:(filterMass p (some b):ℝ)/(unitMass p:ℝ)≤1:=(div_le_one pos).mpr (by exact_mod_cast filter_mass_le hp b)
    change 0≤_*primitivePatternRate s ∧ _*primitivePatternRate s≤1
    exact ⟨mul_nonneg (by positivity) lo,(mul_le_mul bound hi lo zero_le_one).trans_eq (one_mul _)⟩

def filterProduct (s:List (ℕ × Option Bool)):ℕ:=(s.map (fun z=>filterMass z.1 z.2)).prod

theorem rate_product (s:List (ℕ × Bool)) (hs:∀p∈s.map Prod.fst,splitPrime p):
    (filterProduct (specified s):ℝ)=primitivePatternRate s*(filterProduct (bare (s.map Prod.fst)):ℝ):=by
  induction s with
  | nil=>norm_num [filterProduct,primitivePatternRate,bare,specified]
  | cons z s ih=>
    rcases z with ⟨p,b⟩
    have pos:0<(unitMass p:ℝ):=by exact_mod_cast unit_mass_pos (hs _ List.mem_cons_self).1
    have tail:=ih (fun q h=>hs _ (List.mem_cons_of_mem _ h))
    change ((filterMass p (some b)*filterProduct (specified s):ℕ):ℝ)=
      ((filterMass p (some b):ℝ)/(unitMass p:ℝ)*primitivePatternRate s)*((unitMass p*filterProduct (bare (s.map Prod.fst)):ℕ):ℝ)
    push_cast;rw [tail];field_simp [pos.ne']

theorem rate_padded (s:List (ℕ × Bool)) (extra:List ℕ) (hs:∀p∈s.map Prod.fst,splitPrime p):
    (filterProduct (specified s++bare extra):ℝ)=primitivePatternRate s*(filterProduct (bare (s.map Prod.fst++extra)):ℝ):=by
  have join (a b:List (ℕ × Option Bool)):filterProduct (a++b)=filterProduct a*filterProduct b:=by simp [filterProduct]
  rw [show bare (s.map Prod.fst++extra)=bare (s.map Prod.fst)++bare extra by simp [bare],join,join]
  push_cast;rw [rate_product s hs];ring

#print axioms rate_bounds
#print axioms rate_padded
end PowerfulEuclid.EqualityCase

