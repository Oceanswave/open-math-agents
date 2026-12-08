import PriorUpper
import Mathlib
namespace FourthKernel.ExceptionRuns
open Finset OMA.S_oeis_a121571

def weight (ps:List ℕ):ℕ:=(ps.map (fun p=>p^4)).sum

def bridgeCheck (g:ℕ):List ℕ→Bool
  | []=>true
  | p::ps=>decide (p^4 ≤ weight ps+g) && bridgeCheck g ps

theorem subset_near (g:ℕ) (gp:0<g) (ps:List ℕ) (nd:ps.Nodup) (ok:bridgeCheck g ps=true)
    {n:ℕ} (bound:n ≤ weight ps):∃s:Finset ℕ,(∀q∈s,q∈ps) ∧ n ≤ ∑q∈s,q^4 ∧ ∑q∈s,q^4 < n+g:=by
  induction ps generalizing n with
  | nil=>
    have eq:n=0:=by simpa [weight] using bound
    exact ⟨∅,by simp,by simp [eq],by simpa [eq] using gp⟩
  | cons p ps ih=>
    obtain ⟨cut,tail⟩:=Bool.and_eq_true_iff.mp ok
    have room:p^4 ≤ weight ps+g:=of_decide_eq_true cut
    obtain ⟨fresh,nodup⟩:=List.nodup_cons.mp nd
    have b:n ≤ p^4+weight ps:=by simpa [weight] using bound
    by_cases small:n ≤ weight ps
    · obtain ⟨s,sub,lo,hi⟩:=ih nodup tail small
      exact ⟨s,fun q h=>List.mem_cons_of_mem _ (sub q h),lo,hi⟩
    by_cases mid:n ≤ p^4
    · exact ⟨{p},by simp,by simpa using mid,by simpa using (show p^4<n+g by omega)⟩
    obtain ⟨s,sub,lo,hi⟩:=ih nodup tail (n:=n-p^4) (by omega)
    have no:p∉s:=fun hp=>fresh (sub p hp)
    refine ⟨insert p s,?_,?_,?_⟩
    · intro q h
      rcases mem_insert.mp h with rfl|m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub q m)
    · rw [sum_insert no];omega
    · rw [sum_insert no];omega

def basis:List ℕ:=[401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

set_option maxRecDepth 16000 in
theorem basis_checks:basis.Nodup ∧ bridgeCheck 167273 basis=true ∧ weight basis=360832085598 ∧
    ∀p∈basis,p.Prime:=by decide +kernel

theorem every_window (n:ℕ):∃k:ℕ,n ≤ k ∧ k<n+167273 ∧ Rep k:=by
  by_cases high:340250525752<n
  · exact ⟨n,le_rfl,by omega,NoePrior.upper n high⟩
  obtain ⟨nd,ok,eq,prime⟩:=basis_checks
  obtain ⟨s,sub,lo,hi⟩:=subset_near 167273 (by decide) basis nd ok (n:=n) (by omega)
  exact ⟨_,lo,hi,s,fun p h=>prime p (sub p h),rfl⟩

def earlier:Finset ℕ:=(range 29).filter Nat.Prime

theorem lower_boundary:Rep 540008:=by
  refine ⟨earlier,fun p hp=>(mem_filter.mp hp).2,?_⟩
  decide +kernel

theorem upper_boundary:Rep 707281:=by
  refine ⟨{29},?_,by decide⟩
  intro p h;rw [mem_singleton] at h;subst p;decide

theorem longest_block {n:ℕ} (lo:540008<n) (hi:n<707281):¬Rep n:=by
  rintro ⟨s,prime,eq⟩
  have sub:s⊆earlier:=by
    intro p hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,prime p hp⟩
    by_contra! le
    have big:29^4 ≤ p^4:=Nat.pow_le_pow_left le 4
    have small:p^4 ≤ ∑q∈s,q^4:=single_le_sum (f:=fun q:ℕ=>q^4) (fun q _=>Nat.zero_le _) hp
    omega
  have bound:∑q∈s,q^4 ≤ ∑q∈earlier,q^4:=sum_le_sum_of_subset_of_nonneg sub (fun q _ _=>Nat.zero_le _)
  have val:∑q∈earlier,q^4=540008:=by decide +kernel
  omega

theorem sharp_length: (∀ n:ℕ, ∃ k:ℕ,n ≤ k ∧ k<n+167273 ∧ Rep k) ∧
    (∀ n:ℕ,540009 ≤ n → n ≤ 707280 → ¬Rep n) ∧ Rep 540008 ∧ Rep 707281:=
  ⟨every_window,fun _ a b=>longest_block (by omega) (by omega),lower_boundary,upper_boundary⟩

#print axioms subset_near
#print axioms basis_checks
#print axioms sharp_length
end FourthKernel.ExceptionRuns

