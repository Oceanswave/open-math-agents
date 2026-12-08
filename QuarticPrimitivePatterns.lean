import QuarticPrimitiveLocalLaw
namespace PowerfulEuclid.EqualityCase

def filterPrime (p:ℕ) (t:Option Bool) (x y:ℕ):Prop:=
  match t with
  | none=>primitiveAt p x y
  | some b=>primitiveTagged p b x y

def unitMass (p:ℕ):ℕ:=p^4-p^2
def filterMass (p:ℕ) (t:Option Bool):ℕ:=
  match t with
  | none=>unitMass p
  | some b=>if b then hitMass p else unitMass p-hitMass p

def cleanPattern:List (ℕ × Option Bool)→ℕ→ℕ→Prop
  | [],_,_=>True
  | (p,t)::s,x,y=>filterPrime p t x y ∧ cleanPattern s x y

theorem prime_product_positive (s:List ℕ) (prime:∀p∈s,p.Prime):0<sieveMod s:=by
  induction s with
  | nil=>decide
  | cons q s ih=>exact mul_pos (pow_pos (prime q List.mem_cons_self).pos _) (ih (fun p h=>prime p (List.mem_cons_of_mem _ h)))

theorem prime_product_coprime {p:ℕ} {s:List ℕ} (hp:p.Prime) (abs:p∉s) (prime:∀q∈s,q.Prime):
    Nat.Coprime (p^2) (sieveMod s):=by
  induction s with
  | nil=>simp [sieveMod]
  | cons q qs ih=>
    have ne:p≠q:=fun e=>abs (e ▸ List.mem_cons_self)
    exact Nat.Coprime.mul_right (((Nat.coprime_primes hp (prime _ List.mem_cons_self)).mpr ne).pow _ _)
      (ih (fun h=>abs (List.mem_cons_of_mem _ h)) (fun v h=>prime _ (List.mem_cons_of_mem _ h)))

theorem filter_stable (p:ℕ) (t:Option Bool):Stable (p^2) (filterPrime p t):=by
  cases t with
  | none=>exact primitive_at_stable p
  | some b=>intro x y a c h j;exact and_congr (primitive_at_stable p h j) (tagged_stable p b h j)

theorem clean_pattern_stable (s:List (ℕ × Option Bool)):Stable (sieveMod (s.map Prod.fst)) (cleanPattern s):=by
  induction s with
  | nil=>intro _ _ _ _ _ _;rfl
  | cons z s ih=>rcases z with ⟨p,t⟩;exact stable_and (filter_stable p t) ih

theorem primitive_pattern_census (s:List (ℕ × Option Bool)) (nd:(s.map Prod.fst).Nodup)
    (prime:∀p∈s.map Prod.fst,p.Prime) (split:∀p b,(p,some b)∈s → splitPrime p):
    Nat.card (Census (sieveMod (s.map Prod.fst)) (cleanPattern s))=
    (s.map (fun z=>filterMass z.1 z.2)).prod:=by
  induction s with
  | nil=>
    change Nat.card {z:Fin 1 × Fin 1 // True}=1
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _=>trivial)),Nat.card_prod];simp
  | cons a s ih=>
    rcases a with ⟨p,t⟩
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    have hp:=prime _ List.mem_cons_self
    have hs:∀q∈s.map Prod.fst,q.Prime:=fun q h=>prime _ (List.mem_cons_of_mem _ h)
    have rest:=ih tail hs (fun q b h=>split q b (List.mem_cons_of_mem _ h))
    have local_:Nat.card (Census (p^2) (filterPrime p t))=filterMass p t:=by
      cases t with
      | none=>exact local_primitive_card hp.pos
      | some b=>exact primitive_tagged_count (split p b List.mem_cons_self) b
    change Nat.card (Census (p^2*sieveMod (s.map Prod.fst)) (fun x y=>filterPrime p t x y ∧ cleanPattern s x y))=
      filterMass p t*(s.map (fun z=>filterMass z.1 z.2)).prod
    rw [census_mul (pow_pos hp.pos _) (prime_product_positive _ hs) (prime_product_coprime hp abs hs) (filter_stable p t) (clean_pattern_stable s),local_,rest]

#print axioms primitive_pattern_census
end PowerfulEuclid.EqualityCase

