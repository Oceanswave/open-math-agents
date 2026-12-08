import PrimitiveSingletonPrimes
namespace PowerfulEuclid.EqualityCase
open Finset Filter Set
open scoped Topology

noncomputable def singletonFactors (lo x y:ℕ):Finset ℕ:=by
  classical
  exact (x^4+y^4).primeFactors.filter (fun p=>lo<p ∧ splitPrime p ∧ depthIs p 1 x y)

theorem singleton_mem {lo x y p:ℕ}:p∈singletonFactors lo x y ↔ lo<p ∧ splitPrime p ∧ depthIs p 1 x y:=by
  classical
  unfold singletonFactors
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  obtain ⟨_,hp,h1,h2⟩:=h
  exact Nat.mem_primeFactors.mpr ⟨hp.1,by simpa using h1,fun eq=>h2 (by rw [eq];exact dvd_zero _)⟩

theorem singleton_mono {a b x y:ℕ} (ab:a≤b):singletonFactors b x y⊆singletonFactors a x y:=by
  intro p hp
  obtain ⟨gt,h⟩:=singleton_mem.mp hp
  exact singleton_mem.mpr ⟨ab.trans_lt gt,h⟩

theorem count_iff_many (k lo x y:ℕ):k≤(singletonFactors lo x y).card ↔ manySingletons k lo x y:=by
  classical
  induction k generalizing lo with
  | zero=>simp [manySingletons]
  | succ k ih=>
    constructor
    · intro large
      let s:=singletonFactors lo x y
      have non:s.Nonempty:=Finset.card_pos.mp (show 0<s.card by dsimp[s];omega)
      let p:=s.min' non
      have hp:p∈s:=Finset.min'_mem s non
      obtain ⟨gt,split,depth⟩:=singleton_mem.mp hp
      have sub:s.erase p⊆singletonFactors p x y:=by
        intro q hq
        obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hq
        have le:p≤q:=Finset.min'_le _ _ mem
        exact singleton_mem.mpr ⟨by omega,(singleton_mem.mp mem).2⟩
      have ct:=Finset.card_le_card sub
      have erase:=Finset.card_erase_of_mem hp
      change k+1 ≤ s.card at large
      exact ⟨p,gt,split,depth,(ih p).mp (by omega)⟩
    · rintro ⟨p,gt,split,depth,more⟩
      have hp:p∈singletonFactors lo x y:=singleton_mem.mpr ⟨gt,split,depth⟩
      have sub:singletonFactors p x y⊆(singletonFactors lo x y).erase p:=by
        intro q hq
        exact Finset.mem_erase.mpr ⟨(singleton_mem.mp hq).1.ne',singleton_mono gt.le hq⟩
      have ct:=Finset.card_le_card sub
      have er:=Finset.card_erase_of_mem hp
      have pos:=Finset.card_pos.mpr ⟨p,hp⟩
      have tail:=(ih p).mpr more
      omega

theorem counts_diverge_in_probability (k lo:ℕ):
    Tendsto (pairFraction (fun x y=>(singletonFactors lo x y).card<k)) atTop (𝓝 0) ∧
    Tendsto (conditionalFraction (fun x y=>(singletonFactors lo x y).card<k)) atTop (𝓝 0):=by
  have eq:(fun x y=>(singletonFactors lo x y).card<k)=(fun x y=>¬manySingletons k lo x y):=by
    funext x y;apply propext;rw [←count_iff_many];omega
  rw [eq];exact ⟨singleton_prime_density_zero k lo,primitive_singleton_density_zero k lo⟩
#print axioms singleton_mem
#print axioms count_iff_many
#print axioms counts_diverge_in_probability
end PowerfulEuclid.EqualityCase

