import SplitPrimeReciprocals
import QuarticShellRecurrence
import MinimumValuationProfile
namespace PowerfulEuclid.EqualityCase

def sieveMod : List ℕ → ℕ
  | [] => 1
  | p::ps => p^2*sieveMod ps

def sievePass : List ℕ → ℕ → ℕ → Prop
  | [],_,_ => True
  | p::ps,x,y => ¬depthIs p 1 x y ∧ sievePass ps x y

theorem no_single_stable (p:ℕ):Stable (p^2) (fun x y=>¬depthIs p 1 x y):=by
  intro x y a b h k
  exact not_congr (depth_stable p 1 h k)

theorem pass_stable (ps:List ℕ):Stable (sieveMod ps) (sievePass ps):=by
  induction ps with
  | nil=>intro _ _ _ _ _ _;rfl
  | cons p ps ih=>exact stable_and (no_single_stable p) ih

theorem single_count {p:ℕ} (hp:splitPrime p):
    Nat.card (Census (p^2) (depthIs p 1))=4*p*(p-1)^2:=by
  have split:p%8=1:=(ZMod.natCast_eq_natCast_iff' p 1 8).mp (by simpa using hp.2)
  have odd:p≠2:=by rintro rfl; contradiction
  have h:=(odd_shell_initial hp.1 odd).2 0 (by decide)
  rw [Nat.card_congr (depthEquiv p 1)]
  unfold exactCountZ at h
  simp only [nonsingularRoots,split,if_true,Nat.cast_ofNat,Nat.zero_add,pow_one] at h
  exact_mod_cast (show (Nat.card (ExactQuartic p 1):ℤ)=((4*p*(p-1)^2:ℕ):ℤ) by
    rw [h];push_cast [Nat.cast_sub (show 1≤p from hp.1.pos)];ring)

def localGood (p:ℕ):ℕ:=p^4-4*p*(p-1)^2

theorem local_good_count {p:ℕ} (hp:splitPrime p):
    Nat.card (Census (p^2) (fun x y=>¬depthIs p 1 x y))=localGood p:=by
  classical
  let P:=fun z:Fin (p^2) × Fin (p^2)=>depthIs p 1 z.1.val z.2.val
  have e:=Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin] at e
  change Nat.card (Census (p^2) (depthIs p 1))+Nat.card (Census (p^2) (fun x y=>¬depthIs p 1 x y))=p^2*p^2 at e
  rw [single_count hp,show p^2*p^2=p^4 by ring] at e
  unfold localGood;omega

theorem sieveMod_pos {ps:List ℕ} (h:∀p∈ps,splitPrime p):0<sieveMod ps:=by
  induction ps with
  | nil=>decide
  | cons p ps ih=>exact mul_pos (pow_pos (h _ List.mem_cons_self).1.pos _) (ih (fun q hq=>h _ (List.mem_cons_of_mem _ hq)))

theorem coprime_sieve {p:ℕ} {ps:List ℕ} (hp:p.Prime) (abs:p∉ps) (h:∀q∈ps,splitPrime q):Nat.Coprime (p^2) (sieveMod ps):=by
  induction ps with
  | nil=>simp [sieveMod]
  | cons q qs ih=>
    have nq:p≠q:=fun eq=>abs (eq ▸ List.mem_cons_self)
    have head:=Nat.coprime_primes hp (h _ List.mem_cons_self).1
    exact Nat.Coprime.mul_right ((head.mpr nq).pow _ _) (ih (fun hm=>abs (List.mem_cons_of_mem _ hm)) (fun k hk=>h _ (List.mem_cons_of_mem _ hk)))

theorem sieve_count {ps:List ℕ} (nd:ps.Nodup) (h:∀p∈ps,splitPrime p):
    Nat.card (Census (sieveMod ps) (sievePass ps))=(ps.map localGood).prod:=by
  induction ps with
  | nil=>
    change Nat.card {z:Fin 1 × Fin 1 // True}=1
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _=>trivial)),Nat.card_prod];simp
  | cons p ps ih=>
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    have hp:=h _ List.mem_cons_self
    have hs:∀q∈ps,splitPrime q:=fun q hq=>h _ (List.mem_cons_of_mem _ hq)
    change Nat.card (Census (p^2*sieveMod ps) (fun x y=>¬depthIs p 1 x y ∧ sievePass ps x y))=localGood p*(ps.map localGood).prod
    rw [census_mul (pow_pos hp.1.pos _) (sieveMod_pos hs) (coprime_sieve hp.1 abs hs) (no_single_stable p) (pass_stable ps),local_good_count hp,ih tail hs]

#print axioms single_count
#print axioms sieve_count
end PowerfulEuclid.EqualityCase

