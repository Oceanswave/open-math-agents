import TenFanBranches
import FanProbeEquivalence
import FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FiniteFan.mirror MinkowskiSeparation.Bisection.FiniteFan.mirror_dead from FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FanDecision.quot_bounds MinkowskiSeparation.Bisection.FanDecision.mem_probes from FanProbeEquivalence
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

def frame (s:Registers) (i:ℕ):Registers:=fanState (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| i
def branchList (t:ℕ):List ℕ:=[0,1,t-7,t-6,t-5,t-4,t-3,t-2,t-1,t]
def outerBranch (s:Registers) (i:ℕ):Registers:=left (frame s i)

private theorem mem_ten {i t:ℕ} (le:i ≤ t) (near:i ≤ 1 ∨ t < i+8):i∈branchList t:=by
  simp only [branchList,List.mem_cons,List.not_mem_nil,or_false];omega
private theorem near_of_mem {i t:ℕ} (h:i∈branchList t):i ≤ 1 ∨ t < i+8:=by
  simp only [branchList,List.mem_cons,List.not_mem_nil,or_false] at h;omega

private theorem frame_zero (s:Registers):frame s 0=
    if midpoint s ≤ 0 then MinkowskiSeparation.Bisection.FiniteFan.mirror (other s) else other s:=by
  rcases s with ⟨b,d,l,h⟩
  by_cases side:midpoint (b,d,l,h) ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [midpoint] at side;omega
    have mg:margin (b,d,l,h)=d-2*h:=min_eq_right cmp
    simp [frame,outerDen,side,other,fanState,mg,abs_of_nonpos side,
      MinkowskiSeparation.Bisection.FiniteFan.mirror,right]
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [midpoint] at side;omega
    have mg:margin (b,d,l,h)=b-2*l:=min_eq_left cmp
    simp [frame,outerDen,side,other,fanState,mg,abs_of_nonneg (le_of_not_ge side),left]

private theorem frame_equiv (s:Registers):persistent (other s) ↔ persistent (frame s 0):=by
  rw [frame_zero]
  split
  · simp only [persistent,MinkowskiSeparation.Bisection.FiniteFan.mirror_dead]
  · rfl

theorem ten_on_path (n:ℕ) (mp:0 ≤ margin (registers n)) (no:probeFlag 1 true (registers n)=false):
    persistent (other (registers n)) ↔ ∃ i:ℕ,i ≤ lastProbe (registers n) ∧
      i∈branchList (lastProbe (registers n)) ∧ persistent (outerBranch (registers n) i):=by
  let s:=registers n
  obtain ⟨b,d⟩:=den_positive n
  have ep:0 < outerDen s:=by unfold outerDen;split <;> first | exact b | exact d
  have gp:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  have den:0 < s.1+s.2.1:=add_pos b d
  obtain ⟨fits,stop⟩:=MinkowskiSeparation.Bisection.FanDecision.quot_bounds s mp gp
  have reject (j:ℕ) (jp:0 < j) (jt:j ≤ lastProbe s) (near:nearEnd (lastProbe s) j):
      ¬hitAt 1 (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| j:=by
    intro hit
    have yy:probeFlag 1 true s=true:=List.any_eq_true.mpr
      ⟨j,MinkowskiSeparation.Bisection.FanDecision.mem_probes jt near,decide_eq_true ⟨jt,fun _=>jp,hit⟩⟩
    rw [no] at yy;contradiction
  change persistent (other s) ↔ _
  rw [frame_equiv]
  change persistent (fanState (outerDen s) _ _ _ 0) ↔ _
  rw [ten_branches ep den gp.le fits stop reject]
  constructor
  · rintro ⟨i,it,near,live⟩;exact ⟨i,it,mem_ten it near,live⟩
  · rintro ⟨i,it,mem,live⟩;exact ⟨i,it,near_of_mem mem,live⟩

private theorem eventual_iff (s:Registers):(∃ d:ℕ,extinct d s=true) ↔ ¬persistent s:=by
  constructor
  · rintro ⟨d,dead⟩ live;have z:=live d;rw [dead] at z;contradiction
  · intro h
    obtain ⟨d,not_⟩:=not_forall.mp h
    exact ⟨d,by cases b:extinct d s <;> simp_all⟩

theorem five_iff_ten : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,3429736 ≤ 16+n → passes (registers n) →
      probeFlag 1 true (registers n)=false ∧
      (probeFlag 2 false (registers n)=true →
        ∀ i:ℕ,i ≤ lastProbe (registers n) → i∈branchList (lastProbe (registers n)) →
          ∃ d:ℕ,extinct d (outerBranch (registers n) i)=true):=by
  rw [five_iff_probes]
  constructor
  · intro original n late pass
    obtain ⟨no,eliminate⟩:=original n late pass
    refine ⟨no,?_⟩
    intro flag i it member
    apply (eventual_iff _).mpr
    intro live
    exact (eventual_iff _).mp (eliminate flag) ((ten_on_path n pass.1.le no).mpr ⟨i,it,member,live⟩)
  · intro refined n late pass
    obtain ⟨no,all⟩:=refined n late pass
    refine ⟨no,?_⟩
    intro flag
    apply (eventual_iff _).mpr
    intro live
    obtain ⟨i,it,member,pers⟩:=(ten_on_path n pass.1.le no).mp live
    exact (eventual_iff _).mp (all flag i it member) pers
#print axioms ten_on_path
#print axioms five_iff_ten
end MinkowskiSeparation.Bisection.FanDecision

