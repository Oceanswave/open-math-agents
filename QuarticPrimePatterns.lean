import QuarticSingletonCount
namespace PowerfulEuclid.EqualityCase

def taggedSingleton (p:ℕ) (hit:Bool) (x y:ℕ):Prop:=
  if hit then depthIs p 1 x y else ¬depthIs p 1 x y

def taggedCount (p:ℕ) (hit:Bool):ℕ:=if hit then 4*p*(p-1)^2 else localGood p

def matchesPattern : List (ℕ × Bool) → ℕ → ℕ → Prop
  | [],_,_=>True
  | (p,b)::tail,x,y=>taggedSingleton p b x y ∧ matchesPattern tail x y

theorem tagged_stable (p:ℕ) (b:Bool):Stable (p^2) (taggedSingleton p b):=by
  cases b
  · exact no_single_stable p
  · exact depth_stable p 1

theorem tagged_count {p:ℕ} (hp:splitPrime p) (b:Bool):
    Nat.card (Census (p^2) (taggedSingleton p b))=taggedCount p b:=by
  cases b
  · exact local_good_count hp
  · exact single_count hp

theorem pattern_stable (s:List (ℕ × Bool)):
    Stable (sieveMod (s.map Prod.fst)) (matchesPattern s):=by
  induction s with
  | nil=>intro _ _ _ _ _ _;rfl
  | cons entry s ih=>rcases entry with ⟨p,b⟩;exact stable_and (tagged_stable p b) ih

theorem pattern_count (s:List (ℕ × Bool)) (distinct:(s.map Prod.fst).Nodup)
    (split:∀p∈s.map Prod.fst,splitPrime p):
    Nat.card (Census (sieveMod (s.map Prod.fst)) (matchesPattern s))=
      (s.map (fun v=>taggedCount v.1 v.2)).prod:=by
  induction s with
  | nil=>
    change Nat.card {z:Fin 1 × Fin 1 // True}=1
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _=>trivial)),Nat.card_prod];simp
  | cons entry s ih=>
    rcases entry with ⟨p,b⟩
    obtain ⟨abs,nd⟩:=List.nodup_cons.mp distinct
    have hp:=split p List.mem_cons_self
    have hs:∀q∈s.map Prod.fst,splitPrime q:=fun q h=>split q (List.mem_cons_of_mem _ h)
    change Nat.card (Census (p^2*sieveMod (s.map Prod.fst)) (fun x y=>taggedSingleton p b x y ∧ matchesPattern s x y))=
      taggedCount p b*(s.map (fun v=>taggedCount v.1 v.2)).prod
    rw [census_mul (pow_pos hp.1.pos _) (sieveMod_pos hs) (coprime_sieve hp.1 abs hs) (tagged_stable p b) (pattern_stable s),tagged_count hp,ih nd hs]

#print axioms pattern_count
end PowerfulEuclid.EqualityCase

