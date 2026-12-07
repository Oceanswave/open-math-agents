import SixFanProbes
import ForcedSignedScan
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

def lastProbe (s:Registers):ℕ:=(margin s/|midpoint s|).toNat
def probeList (t:ℕ):List ℕ:=[0,1,t-3,t-2,t-1,t]
instance (c e w m g:ℤ) (j:ℕ):Decidable (hitAt c e w m g j):=by unfold hitAt;infer_instance

def probeFlag (c:ℤ) (positiveOnly:Bool) (s:Registers):Bool:=
  (probeList (lastProbe s)).any (fun j=>decide (j ≤ lastProbe s ∧ (positiveOnly=true → 0 < j) ∧
    hitAt c (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| j))

private theorem mem_probes {j t:ℕ} (le:j ≤ t) (near:nearEnd t j):j∈probeList t:=by
  simp only [probeList,List.mem_cons,List.not_mem_nil,or_false]
  unfold nearEnd at near
  omega

private theorem quot_bounds (s:Registers) (mp:0 ≤ margin s) (gp:0 < |midpoint s|):
    (lastProbe s:ℤ)*|midpoint s| ≤ margin s ∧ margin s < ((lastProbe s:ℤ)+1)*|midpoint s|:=by
  have cast:((lastProbe s:ℕ):ℤ)=margin s/|midpoint s|:=Int.toNat_of_nonneg (Int.ediv_nonneg mp gp.le)
  have e:=Int.emod_add_mul_ediv (margin s) |midpoint s|
  have lo:=Int.emod_nonneg (margin s) gp.ne'
  have hi:=Int.emod_lt_of_pos (margin s) gp
  rw [cast,add_mul,one_mul,mul_comm (margin s/|midpoint s|)]
  omega

theorem no_five_of_flag (n:ℕ) (yes:probeFlag 1 true (registers n)=true):
    ¬(type_of% @OMA.S_oeis_a048820.main):=by
  obtain ⟨j,_,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨_,pos,b⟩:=of_decide_eq_true hit
  exact signed_fan_counterexample n j (pos rfl) (by simpa only [hitAt,one_mul] using b)

theorem finite_clear_of_flag (n:ℕ) (mp:0 ≤ margin (registers n)) (no:probeFlag 2 false (registers n)=false):
    extinct (lastProbe (registers n)+1) (other (registers n))=true:=by
  let s:=registers n
  have gp:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  obtain ⟨fits,stop⟩:=quot_bounds s mp gp
  have w:0 ≤ s.1+s.2.1:=add_nonneg (den_positive n).1.le (den_positive n).2.le
  have e:0 ≤ outerDen s:=by
    unfold outerDen;split <;> first | exact (den_positive n).2.le | exact (den_positive n).1.le
  apply clear_sibling s _ (by simpa only [Nat.cast_add,Nat.cast_one] using stop)
  apply six_clear e w gp.le fits
  intro j jt near hit
  have yes:probeFlag 2 false s=true:=List.any_eq_true.mpr
    ⟨j,mem_probes jt near,decide_eq_true ⟨jt,by simp,hit⟩⟩
  rw [no] at yes
  contradiction

theorem five_iff_probes : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,3429736 ≤ 16+n → passes (registers n) →
      probeFlag 1 true (registers n)=false ∧
      (probeFlag 2 false (registers n)=true → ∃ k:ℕ,extinct k (other (registers n))=true):=by
  constructor
  · intro full n _ _
    constructor
    · cases yes:probeFlag 1 true (registers n) with
      | false=>rfl
      | true=>exact (no_five_of_flag n yes full).elim
    · intro _;exact five_iff.mp full n
  · intro tests
    apply five_sharp_iff.mpr
    intro n _ pass
    by_cases early:16+n < 3429736
    · exact ⟨1,(forced_scan n early).2⟩
    · obtain ⟨_,close⟩:=tests n (by omega) pass
      cases h:probeFlag 2 false (registers n) with
      | false=>exact ⟨_,finite_clear_of_flag n pass.1.le h⟩
      | true=>exact close h
#print axioms no_five_of_flag
#print axioms finite_clear_of_flag
#print axioms five_iff_probes
end MinkowskiSeparation.Bisection.FanDecision

