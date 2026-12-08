import PrimitivePatternFactors
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology

theorem coprime_pattern_limit (s:List (ℕ × Bool)) (nd:(s.map Prod.fst).Nodup) (hs:∀p∈s.map Prod.fst,splitPrime p):
    Tendsto (conditionalFraction (matchesPattern s)) atTop (𝓝 (primitivePatternRate s)):=by
  classical
  obtain ⟨lo,hi⟩:=rate_bounds s hs
  apply primitive_sieve_limit _ lo hi
  intro B bp
  let ps:=s.map Prod.fst
  let ext:=((range (B+1)).filter (fun p:ℕ=>p.Prime ∧ p∉ps)).toList
  let keys:=ps++ext
  let tags:=specified s++bare ext
  have eq1:tags.map Prod.fst=keys:=by simp [tags,keys,ps,specified_keys,bare_keys]
  have eq2:(bare keys).map Prod.fst=keys:=bare_keys _
  have extra (p:ℕ):p∈ext ↔ p≤B ∧ p.Prime ∧ p∉ps:=by simp [ext,Nat.lt_succ_iff]
  have distinct:keys.Nodup:=by
    apply List.nodup_append.mpr
    exact ⟨nd,Finset.nodup_toList _,fun p h q j e=>((extra q).mp j).2.2 (e ▸ h)⟩
  have prime:∀p∈keys,p.Prime:=by
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact (hs _ h).1
    · exact ((extra p).mp h).2.1
  have covered (p:ℕ) (hp:p.Prime) (h:p≤B):p∈keys:=by
    by_cases yes:p∈ps
    · exact List.mem_append_left _ yes
    · exact List.mem_append_right _ ((extra p).mpr ⟨h,hp,yes⟩)
  have tagged (p:ℕ) (b:Bool) (h:(p,some b)∈tags):splitPrime p:=by
    rcases List.mem_append.mp h with a|a
    · obtain ⟨⟨q,c⟩,mem,e⟩:=List.mem_map.mp a
      have e':q=p:=congrArg Prod.fst e
      exact e' ▸ hs _ (List.mem_map_of_mem mem)
    · obtain ⟨_,_,e⟩:=List.mem_map.mp a
      have no:(Option.none:Option Bool)=some b:=congrArg Prod.snd e
      cases no
  have none (p:ℕ) (b:Bool) (h:(p,some b)∈bare keys):splitPrime p:=by
    obtain ⟨_,_,e⟩:=List.mem_map.mp h
    have no:(Option.none:Option Bool)=some b:=congrArg Prod.snd e
    cases no
  have base (x y:ℕ) (c:x.Coprime y):∀p∈keys,primitiveAt p x y:=fun p j=>coprime_truncated c p p (prime _ j) le_rfl
  have exact_ (x y:ℕ):cleanPattern tags x y ↔ (∀p∈keys,primitiveAt p x y) ∧ matchesPattern s x y:=by
    rw [show tags=specified s++bare ext from rfl,clean_append,specified_clean,bare_clean]
    change ((∀p∈ps,primitiveAt p x y) ∧ matchesPattern s x y) ∧ (∀p∈ext,primitiveAt p x y) ↔ _
    constructor
    · rintro ⟨⟨l,m⟩,r⟩
      exact ⟨fun p j=>(List.mem_append.mp j).elim (l p) (r p),m⟩
    · rintro ⟨h,m⟩
      exact ⟨⟨fun p j=>h _ (List.mem_append_left _ j),m⟩,fun p j=>h _ (List.mem_append_right _ j)⟩
  refine ⟨cleanPattern tags,cleanPattern (bare keys),fun x y c hit=>(exact_ x y).mpr ⟨base x y c,hit⟩,?_,
    fun x y c=>(bare_clean _ _ _).mpr (base x y c),?_,?_⟩
  · intro x y h
    obtain ⟨a,b⟩:=(exact_ x y).mp h
    exact ⟨fun p hp fit=>a _ (covered p hp fit),b⟩
  · intro x y h p hp fit
    exact (bare_clean _ _ _).mp h p (covered _ hp fit)
  · have num:=positive_clean_limit tags (eq1 ▸ distinct) (eq1 ▸ prime) tagged
    have den:=positive_clean_limit (bare keys) (by rwa [eq2]) (by rwa [eq2]) none
    rw [eq1] at num
    rw [eq2] at den
    have res:=num.sub (den.const_mul (primitivePatternRate s))
    have rel:(filterProduct tags:ℝ)=primitivePatternRate s*(filterProduct (bare keys):ℝ):=rate_padded s ext hs
    have zero:(filterProduct tags:ℝ)/(sieveMod keys:ℝ)^2-
        primitivePatternRate s*((filterProduct (bare keys):ℝ)/(sieveMod keys:ℝ)^2)=0:=by rw [rel];ring
    exact zero ▸ res

#print axioms coprime_pattern_limit
end PowerfulEuclid.EqualityCase

