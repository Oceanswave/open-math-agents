import SevenSparse
import EightSeed
namespace PrimeFourthCover.Eight
open PrimeFourthWindows.Gaps PrimeFourthRows PrimeFourthBand Finset

def legitimate (p d : ℕ) := primeList.contains p && decide (PrimeFourthCover.W p=d)
def inWindow (d q : ℕ) := decide (160000000+d≤q ∧ q<395077635+d ∧ q<2*d)
def usable (q d : ℕ) := inWindow d q && !markedGap gaps off (q-d-160000000)

private theorem add_prime {q p d : ℕ} (legit : legitimate p d=true) (ok : usable q d=true) : Reach 8 q := by
  obtain ⟨inside,w⟩ := Bool.and_eq_true_iff.mp legit
  obtain ⟨range,clean⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,h,distinct⟩ := of_decide_eq_true range
  have wt := of_decide_eq_true w
  obtain ⟨T,sub,card,total⟩ := seven_sound (q:=q-d) (by omega) (by omega) (by simpa using clean)
  have nonmem : p∉T := by
    intro hit
    have smaller : PrimeFourthCover.W p≤∑ t∈T,PrimeFourthCover.W t := Finset.single_le_sum (fun i _ => Nat.zero_le _) hit
    rw [total,wt] at smaller
    omega
  have pin : p∈PrimeFourthRows.primes.toFinset := by
    rw [primes_explicit,List.mem_toFinset]
    exact List.contains_iff_mem.mp inside
  refine ⟨insert p T,insert_subset pin sub,?_,?_⟩
  · simp [nonmem,card]
  · rw [sum_insert nonmem,total,wt];omega

def checks (lo hi p d : ℕ) (others : List (ℕ×ℕ)) :=
  legitimate p d && (others.all fun z => legitimate z.1 z.2) &&
  decide (160000000+d≤lo ∧ hi<395077635+d ∧ hi<2*d) &&
  visit (fun x => if lo≤x+d ∧ x+d≤hi then others.any (fun z => usable (x+d) z.2) else true)
    gaps (160000000+off)

theorem on_patch {lo hi p d q : ℕ} {others : List (ℕ×ℕ)} (test : checks lo hi p d others=true)
    (low : lo≤q) (high : q≤hi) : Reach 8 q := by
  obtain ⟨⟨⟨leg,all⟩,bounds⟩,checked⟩ := by simpa only [checks,Bool.and_eq_true] using test
  obtain ⟨a,b,c⟩ := of_decide_eq_true bounds
  have win : inWindow d q=true := decide_eq_true ⟨by omega,by omega,by omega⟩
  cases gap : markedGap gaps off (q-d-160000000) with
  | false => exact add_prime leg (by simp [usable,win,gap])
  | true =>
    obtain ⟨offset,hit⟩ := Bool.and_eq_true_iff.mp gap
    have enough := of_decide_eq_true offset
    have yes := visit_sound gaps _ checked hit
    rw [show 160000000+off+(q-d-160000000-off)=q-d by omega,
      show q-d+d=q by omega,if_pos ⟨low,high⟩] at yes
    obtain ⟨z,member,clean⟩ := List.any_eq_true.mp yes
    exact add_prime (List.all_eq_true.mp all z member) clean
def alts0 : List (ℕ×ℕ) := [(461,188188231),(463,191475284),(479,219346552)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c0 : checks 370000000 396356765 467 198178383 alts0=true := by decide +kernel
def alts1 : List (ℕ×ℕ) := [(479,219346552),(491,242166869)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c1 : checks 396356766 468742787 487 234371394 alts1=true := by decide +kernel
def alts2 : List (ℕ×ℕ) := [(491,242166869),(499,258339575),(503,266723142),(509,279679019)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c2 : checks 468742788 546062367 521 307000902 alts2=true := by decide +kernel
def alts3 : List (ℕ×ℕ) := [(509,279679019),(523,311742141)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c3 : checks 546062368 614001803 521 307000902 alts3=true := by decide +kernel
def alts4 : List (ℕ×ℕ) := [(523,311742141),(541,356925699),(557,401060175)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c4 : checks 614001804 746050213 547 373025107 alts4=true := by decide +kernel
def alts5 : List (ℕ×ℕ) := [(557,401060175),(563,418622279),(569,436754938),(571,442928057),(577,461840496),(593,515237580)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c5 : checks 746050214 889776783 587 494699149 alts5=true := by decide +kernel
def alts6 : List (ℕ×ℕ) := [(593,515237580),(599,536408990),(601,543609010),(607,565644440),(613,588343089),(617,603850478),(631,660550758)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c6 : checks 889776784 1006795767 619 611718133 alts6=true := by decide +kernel
def alts7 : List (ℕ×ℕ) := [(631,660550758),(641,703429984),(643,712250315),(647,730139562),(659,785833279)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c7 : checks 1006795768 1152680281 653 757602647 alts7=true := by decide +kernel
def alts8 : List (ℕ×ℕ) := [(659,785833279),(661,795416501),(673,854769496),(677,875272801),(691,949950439)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c8 : checks 1152680282 1301794247 683 906716613 alts8=true := by decide +kernel
def alts9 : List (ℕ×ℕ) := [(691,949950439),(701,1006145595),(719,1113536148)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c9 : checks 1301794248 1417710523 709 1052867449 alts9=true := by decide +kernel
theorem all_eight {q : ℕ} (large : 15976560≤q) (top : q≤1417710523) : Reach 8 q := by
  by_cases early : q<370000000
  · exact base_reach q large early
  by_cases cutoff0 : q≤396356765
  · exact on_patch c0 (by omega) cutoff0
  by_cases cutoff1 : q≤468742787
  · exact on_patch c1 (by omega) cutoff1
  by_cases cutoff2 : q≤546062367
  · exact on_patch c2 (by omega) cutoff2
  by_cases cutoff3 : q≤614001803
  · exact on_patch c3 (by omega) cutoff3
  by_cases cutoff4 : q≤746050213
  · exact on_patch c4 (by omega) cutoff4
  by_cases cutoff5 : q≤889776783
  · exact on_patch c5 (by omega) cutoff5
  by_cases cutoff6 : q≤1006795767
  · exact on_patch c6 (by omega) cutoff6
  by_cases cutoff7 : q≤1152680281
  · exact on_patch c7 (by omega) cutoff7
  by_cases cutoff8 : q≤1301794247
  · exact on_patch c8 (by omega) cutoff8
  exact on_patch c9 (by omega) top
end PrimeFourthCover.Eight
