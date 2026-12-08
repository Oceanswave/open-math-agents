import QuarticSieveTails
namespace PowerfulEuclid.EqualityCase
open Filter Set
open scoped Topology

def manySingletons:ℕ→ℕ→ℕ→ℕ→Prop
  | 0,_,_,_=>True
  | k+1,lo,x,y=>∃p:ℕ,lo<p ∧ splitPrime p ∧ depthIs p 1 x y ∧ manySingletons k p x y

theorem lower_cutoff {k a b x y:ℕ} (le:a≤b) (good:manySingletons k b x y):manySingletons k a x y:=by
  cases k with
  | zero=>trivial
  | succ k=>obtain ⟨p,gt,split,exact_,more⟩:=good;exact ⟨p,le.trans_lt gt,split,exact_,more⟩

theorem pass_failure {ps:List ℕ} {x y:ℕ} (bad:¬sievePass ps x y):∃p∈ps,depthIs p 1 x y:=by
  classical
  induction ps with
  | nil=>exact False.elim (bad trivial)
  | cons p ps ih=>
    by_cases found:depthIs p 1 x y
    · exact ⟨p,List.mem_cons_self,found⟩
    · obtain ⟨q,hq,e⟩:=ih (fun h=>bad ⟨found,h⟩)
      exact ⟨q,List.mem_cons_of_mem _ hq,e⟩

theorem singleton_cover {ps:List ℕ} {k lo x y:ℕ} (hs:∀p∈ps,lo<p ∧ splitPrime p)
    (fail:¬manySingletons (k+1) lo x y):
    sievePass ps x y ∨ ¬manySingletons k ps.sum x y:=by
  classical
  by_cases pass:sievePass ps x y
  · exact Or.inl pass
  right;intro high
  obtain ⟨p,hp,e⟩:=pass_failure pass
  exact fail ⟨p,(hs _ hp).1,(hs _ hp).2,e,lower_cutoff (List.single_le_sum (fun _ _=>Nat.zero_le _) _ hp) high⟩

theorem singleton_prime_density_zero (k lo:ℕ):
    Tendsto (pairFraction (fun x y=>¬manySingletons k lo x y)) atTop (𝓝 0):=by
  induction k generalizing lo with
  | zero=>
    have z(H:ℕ):Nat.card (Census H (fun x y=>¬manySingletons 0 lo x y))=0:=by
      letI:IsEmpty (Census H (fun x y=>¬manySingletons 0 lo x y)):=⟨fun z=>z.2 trivial⟩
      simp
    have eq:pairFraction (fun x y=>¬manySingletons 0 lo x y)=(fun _:ℕ=>(0:ℝ)):=by
      funext H;rw [pairFraction,z,Nat.cast_zero,zero_div]
    rw [eq];exact tendsto_const_nhds
  | succ k ih=>
    apply Metric.tendsto_atTop.mpr
    intro ε ep
    obtain ⟨ps,nd,hs,high⟩:=abundant_above lo (8/ε)
    obtain ⟨T,earlier⟩:=Metric.tendsto_atTop.mp (ih ps.sum) (ε/2) (by positivity)
    refine ⟨max T (sieveMod ps),fun H late=>?_⟩
    have small:=earlier H (le_trans (le_max_left ..) late)
    have oldnn:0≤pairFraction (fun x y=>¬manySingletons k ps.sum x y) H:=by unfold pairFraction;positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg oldnn] at small
    have pass:=pass_box_bound nd (fun p hp=>(hs p hp).2) (le_trans (le_max_right ..) late)
    have th:8<reciprocalSum ps*ε:=(div_lt_iff₀ ep).mp high
    have denom:0<1+reciprocalSum ps:=by have z:=div_pos (by norm_num : (0:ℝ)<8) ep;linarith only [z,high]
    have split:pairFraction (sievePass ps) H < ε/2:=by
      apply (mul_lt_mul_iff_left₀ denom).mp
      apply pass.trans_lt
      nlinarith only [th,ep]
    have union_:=fraction_cover (P:=fun x y=>¬manySingletons (k+1) lo x y) H (fun _ _ h=>singleton_cover hs h)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤pairFraction (fun x y=>¬manySingletons (k+1) lo x y) H by unfold pairFraction;positivity)]
    linarith only [union_,split,small]

#print axioms singleton_cover
#print axioms singleton_prime_density_zero
end PowerfulEuclid.EqualityCase

