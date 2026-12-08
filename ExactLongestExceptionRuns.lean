import LongestExceptionRun
namespace FourthKernel.ExceptionRuns
open Finset OMA.S_oeis_a121571

def avoids (ps:List ℕ) (d n:ℕ):Prop:=∀s:Finset ℕ,(∀q∈s,q∈ps) →
    n ≤ ∑q∈s,q^4 → ∑q∈s,q^4 < n+d → False

def starts (d:ℕ):List ℕ→Finset ℕ
  | []=>∅
  | p::ps=>
    let S:=weight ps
    let W:=p^4
    let G:=starts d ps
    ((G ∪ G.image (·+W)) ∪ {S+1}).filter (fun n=>(S<n ∨ n∈G) ∧ (n+d ≤ W ∨ W ≤ n ∧ n-W∈G))

theorem all_starts (ps:List ℕ) (d:ℕ) (dp:0<d) (nd:ps.Nodup) (ok:bridgeCheck (d+1) ps=true)
    {n:ℕ} (within:n ≤ weight ps) (empty:avoids ps d n):n∈starts d ps:=by
  induction ps generalizing n with
  | nil=>
    have eq:n=0:=by simpa [weight] using within
    exact False.elim (empty ∅ (by simp) (by simp [eq]) (by simpa [eq] using dp))
  | cons p ps ih=>
    obtain ⟨room,old⟩:=Bool.and_eq_true_iff.mp ok
    have cut:p^4 ≤ weight ps+(d+1):=of_decide_eq_true room
    obtain ⟨fresh,nodup⟩:=List.nodup_cons.mp nd
    have bound:n ≤ p^4+weight ps:=by simpa [weight] using within
    have left (small:n ≤ weight ps):n∈starts d ps:=ih nodup old small
      (fun s sub=>empty s (fun q h=>List.mem_cons_of_mem _ (sub q h)))
    have right (large:p^4 ≤ n):n-p^4∈starts d ps:=by
      apply ih nodup old (by omega)
      intro s sub lower upper
      have no:p∉s:=fun hp=>fresh (sub p hp)
      apply empty (insert p s)
      · intro q h;rcases mem_insert.mp h with rfl|h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub q h)
      · rw [sum_insert no];omega
      · rw [sum_insert no];omega
    have skip:n+d ≤ p^4 ∨ p^4<n:=by
      by_contra! h
      exact empty {p} (by simp) (by simpa using h.2) (by simpa using h.1)
    apply mem_filter.mpr
    constructor
    · by_cases small:n ≤ weight ps
      · exact mem_union_left _ (mem_union_left _ (left small))
      by_cases shift:p^4 ≤ n
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨n-p^4,right shift,by omega⟩))
      · exact mem_union_right _ (mem_singleton.mpr (by omega))
    · constructor
      · by_cases h:n ≤ weight ps
        · exact Or.inr (left h)
        · exact Or.inl (lt_of_not_ge h)
      · rcases skip with h|h
        · exact Or.inl h
        · exact Or.inr ⟨h.le,right h.le⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem basis_start_set:starts 167272 basis=
    {540009,1463530,2414170,360829504157,360830454797,360831378318}:=by decide +kernel

def exceptionalBlock (n:ℕ):Prop:=∀k:ℕ,n ≤ k → k<n+167272 → ¬Rep k

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem possible_blocks {n:ℕ} (em:exceptionalBlock n):n∈({540009,1463530,2414170}:Finset ℕ):=by
  have bound:n ≤ 340250525752:=by
    by_contra! h
    exact em n le_rfl (by omega) (NoePrior.upper n h)
  obtain ⟨nd,ok,weight_,prime⟩:=basis_checks
  have emp:avoids basis 167272 n:=by
    intro s sub lo hi
    exact em _ lo hi ⟨s,fun q h=>prime q (sub q h),rfl⟩
  have fit:n ≤ weight basis:=weight_ ▸ bound.trans (by decide : 340250525752 ≤ 360832085598)
  have m:=all_starts basis 167272 (by decide) nd ok fit emp
  rw [basis_start_set] at m
  simp only [mem_insert,mem_singleton] at m ⊢
  omega

theorem listed_blocks {n:ℕ} (hm:n∈({540009,1463530,2414170}:Finset ℕ)):exceptionalBlock n:=by
  have bound:n ≤ 2414170:=by simp only [mem_insert,mem_singleton] at hm;omega
  intro k kn ku
  rintro ⟨s,prime,eq⟩
  let low:=s.filter (fun q=>q<29)
  let high:=s.filter (fun q=>¬q<29)
  have sub:low⊆earlier:=by
    intro q h
    obtain ⟨member,below⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr below,prime q member⟩
  have lowSum:∑q∈low,q^4 ≤ 540008:=by
    calc
      _ ≤ ∑q∈earlier,q^4:=sum_le_sum_of_subset_of_nonneg sub (fun q _ _=>Nat.zero_le _)
      _ = 540008:=by decide +kernel
  have large:high⊆({29,31,37}:Finset ℕ):=by
    intro q h
    obtain ⟨member,q0⟩:=mem_filter.mp h
    have less:q<41:=by
      by_contra! big
      have a:41^4 ≤ q^4:=Nat.pow_le_pow_left big 4
      have b:q^4 ≤ ∑p∈s,p^4:=single_le_sum (f:=fun p:ℕ=>p^4) (fun p _=>Nat.zero_le _) member
      omega
    have table:∀i:Fin 41,29 ≤ i.val → i.val.Prime → i.val∈({29,31,37}:Finset ℕ):=by decide
    exact table ⟨q,less⟩ (show 29≤q by omega) (prime q member)
  have table:∀t∈({29,31,37}:Finset ℕ).powerset,∀a∈({540009,1463530,2414170}:Finset ℕ),
        (∑q∈t,q^4)+540008<a ∨ a+167272 ≤ ∑q∈t,q^4:=by decide +kernel
  have no:=table high (mem_powerset.mpr large) n hm
  have split_:(∑q∈low,q^4)+(∑q∈high,q^4)=∑q∈s,q^4:=sum_filter_add_sum_filter_not .. 
  omega

theorem exactly_three_longest (n:ℕ):exceptionalBlock n ↔ n∈({540009,1463530,2414170}:Finset ℕ):=
  ⟨possible_blocks,listed_blocks⟩

#print axioms all_starts
#print axioms basis_start_set
#print axioms exactly_three_longest
end FourthKernel.ExceptionRuns

