import ExtraSeed
import AllAnchorData
namespace PrimeFourthCover.Large
open Finset PrimeFourthRows PrimeFourthBand PrimeFourthCover
private theorem seed_sub : Extra.seedSet⊆primes.toFinset := by
  rw [primes_explicit]
  decide +kernel

def legit (k z : ℕ) (ps : List ℕ) : Bool :=
  let F:=ps.toFinset
  decide (55+F.card=k ∧ (∑ p ∈ F, W p)=z ∧ Disjoint Extra.seedSet F ∧ F⊆primeList.toFinset)

private theorem shift_seed {k z : ℕ} {ps : List ℕ} (ok : legit k z ps=true)
    (q : ℕ) (low : z+395077637≤q) (high : q≤z+473062584) : Reach k q := by
  let F:=ps.toFinset
  obtain ⟨size,weight,disj,subset⟩ := of_decide_eq_true ok
  obtain ⟨T,sub,card,sum⟩ := Extra.seed_complement (q-z) (by omega) (by omega)
  have d : Disjoint T F := disj.mono_left sub
  have subs : F⊆primes.toFinset := by rw [primes_explicit];exact subset
  refine ⟨T∪F,Finset.union_subset (sub.trans seed_sub) subs,?_,?_⟩
  · rw [Finset.card_union_of_disjoint d,card];exact size
  · change (∑ p ∈ T, W p)=q-z at sum;rw [Finset.sum_union d,sum,weight];omega

def chain (k last atQ : ℕ) : List (ℕ×List ℕ) → Bool
  | [] => decide (last<atQ)
  | (z,ps)::xs =>
    legit k z ps && decide (z+395077637≤atQ ∧ atQ≤z+473062584) &&
      chain k last (z+473062585) xs

theorem all_reach {k last start : ℕ} (xs : List (ℕ×List ℕ)) (ok : chain k last start xs=true)
    (q : ℕ) (lo : start≤q) (hi : q≤last) : Reach k q := by
  induction xs generalizing start with
  | nil =>
    have e := of_decide_eq_true ok
    omega
  | cons a xs ih =>
    obtain ⟨z,ps⟩ := a
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good,range⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨low,_⟩ := of_decide_eq_true range
    by_cases cap : q≤z+473062584
    · exact shift_seed good _ (by omega) cap
    · exact ih rest (by omega)

end PrimeFourthCover.Large
namespace PrimeFourthCover
theorem tail52 : ∀ q, 352017101≤q → q≤1417710523 → Reach 52 q := all_reach values52 c52
theorem tail53 : ∀ q, 390996067≤q → q≤1417710523 → Reach 53 q := all_reach values53 c53
theorem tail54 : ∀ q, 430987421≤q → q≤1417710523 → Reach 54 q := all_reach values54 c54
theorem tail55 : ∀ q, 473062584≤q → q≤1417710523 → Reach 55 q := all_reach values55 c55
def large56 : List (ℕ×List ℕ) := [(53741324,[337]),(130893217,[421]),(198178383,[467]),(266723142,[503]),(311742141,[523]),(373025107,[547]),(442928057,[571]),(515237580,[593]),(588343089,[613]),(660550758,[631]),(730139562,[647]),(795416501,[661]),(854769496,[673]),(906716613,[683]),(949950439,[691])]
set_option maxRecDepth 10000 in
def lg56 : Large.chain 56 1417710523 448818961 large56=true := by decide +kernel
theorem tail56 : ∀ q, 448818961≤q → q≤1417710523 → Reach 56 q := Large.all_reach large56 lg56
def large57 : List (ℕ×List ℕ) := [(114151021,[337, 347]),(191302914,[347, 421]),(267388017,[359, 467]),(344376531,[353, 509]),(421623211,[353, 541]),(496669381,[337, 571]),(568978904,[337, 593]),(642084413,[337, 613]),(714292082,[337, 631]),(791954077,[349, 647]),(864626135,[359, 661]),(939970313,[353, 677]),(1014647951,[353, 691])]
set_option maxRecDepth 10000 in
def lg57 : Large.chain 57 1417710523 509228658 large57=true := by decide +kernel
theorem tail57 : ∀ q, 509228658≤q → q≤1417710523 → Reach 57 q := Large.all_reach large57 lg57
def large58 : List (ℕ×List ℕ) := [(175965536,[337, 347, 349]),(253844175,[337, 359, 421]),(327507735,[337, 367, 467]),(402629977,[337, 359, 509]),(479876657,[337, 359, 541]),(557079078,[337, 347, 571]),(633676416,[337, 353, 593]),(711294047,[337, 359, 613]),(783501716,[337, 359, 631]),(859468914,[337, 367, 647]),(935127562,[337, 379, 661]),(1009667786,[337, 373, 677])]
set_option maxRecDepth 10000 in
def lg58 : Large.chain 58 1417710523 571043173 large58=true := by decide +kernel
theorem tail58 : ∀ q, 571043173≤q → q≤1417710523 → Reach 58 q := Large.all_reach large58 lg58
def large59 : List (ℕ×List ℕ) := [(240663048,[337, 347, 349, 353]),(318541687,[337, 353, 359, 421]),(395312088,[337, 347, 349, 479]),(470822886,[337, 349, 367, 509]),(548069566,[337, 349, 367, 541]),(623181408,[337, 349, 353, 571]),(700003053,[337, 349, 359, 593]),(775991559,[337, 353, 359, 613]),(851694625,[337, 349, 367, 631]),(929232059,[337, 353, 373, 647]),(1006380861,[337, 349, 389, 661])]
set_option maxRecDepth 10000 in
def lg59 : Large.chain 59 1417710523 635740685 large59=true := by decide +kernel
theorem tail59 : ∀ q, 635740685≤q → q≤1417710523 → Reach 59 q := Large.all_reach large59 lg59
def large60 : List (ℕ×List ℕ) := [(309872682,[337, 347, 349, 353, 359]),(387130236,[337, 347, 349, 353, 433]),(464521722,[337, 347, 349, 359, 479]),(541614292,[337, 347, 349, 379, 509]),(618200277,[337, 347, 349, 359, 547]),(694481621,[337, 347, 349, 367, 571]),(771856777,[337, 347, 349, 373, 593]),(849025648,[337, 347, 349, 359, 617]),(926173222,[337, 347, 349, 383, 631]),(1002777817,[337, 347, 349, 359, 653])]
set_option maxRecDepth 10000 in
def lg60 : Large.chain 60 1417710523 704950319 large60=true := by decide +kernel
theorem tail60 : ∀ q, 704950319≤q → q≤1417710523 → Reach 60 q := Large.all_reach large60 lg60
def large61 : List (ℕ×List ℕ) := [(385460710,[337, 347, 349, 353, 359, 367]),(462718264,[337, 347, 349, 353, 367, 433]),(540663261,[337, 347, 349, 353, 373, 479]),(616873584,[337, 347, 349, 353, 359, 521]),(694341816,[337, 347, 349, 353, 373, 547]),(771713178,[337, 347, 349, 353, 359, 577]),(846281672,[337, 347, 349, 353, 359, 599]),(921590815,[337, 347, 349, 353, 359, 619]),(996622327,[337, 347, 349, 353, 389, 631])]
set_option maxRecDepth 10000 in
def lg61 : Large.chain 61 1417710523 780538347 large61=true := by decide +kernel
theorem tail61 : ∀ q, 780538347≤q → q≤1417710523 → Reach 61 q := Large.all_reach large61 lg61
def large62 : List (ℕ×List ℕ) := [(466114371,[337, 347, 349, 353, 359, 367, 373]),(540216476,[337, 347, 349, 353, 359, 367, 439]),(615188971,[337, 347, 349, 353, 359, 379, 479]),(692461612,[337, 347, 349, 353, 359, 367, 521]),(768867526,[337, 347, 349, 353, 359, 379, 547]),(842457667,[337, 347, 349, 353, 359, 383, 571]),(914767190,[337, 347, 349, 353, 359, 383, 593]),(989311188,[337, 347, 349, 353, 359, 367, 617])]
set_option maxRecDepth 10000 in
def lg62 : Large.chain 62 1417710523 861192008 large62=true := by decide +kernel
theorem tail62 : ∀ q, 861192008≤q → q≤1417710523 → Reach 62 q := Large.all_reach large62 lg62
def large63 : List (ℕ×List ℕ) := [(552084108,[337, 347, 349, 353, 359, 367, 373, 379]),(626587996,[337, 347, 349, 353, 359, 367, 373, 443]),(700485765,[337, 347, 349, 353, 359, 367, 373, 487]),(777856512,[337, 347, 349, 353, 359, 367, 373, 523]),(853894338,[337, 347, 349, 353, 359, 367, 389, 547]),(927954867,[337, 347, 349, 353, 359, 367, 373, 577]),(1002523361,[337, 347, 349, 353, 359, 367, 373, 599])]
set_option maxRecDepth 10000 in
def lg63 : Large.chain 63 1417710523 947161745 large63=true := by decide +kernel
theorem tail63 : ∀ q, 947161745≤q → q≤1417710523 → Reach 63 q := Large.all_reach large63 lg63
def large64 : List (ℕ×List ℕ) := [(641741036,[337, 347, 349, 353, 359, 367, 373, 379, 383]),(716244924,[337, 347, 349, 353, 359, 367, 373, 383, 443]),(790142693,[337, 347, 349, 353, 359, 367, 373, 383, 487]),(867513440,[337, 347, 349, 353, 359, 367, 373, 383, 523]),(942641965,[337, 347, 349, 353, 359, 367, 373, 397, 547]),(1017611795,[337, 347, 349, 353, 359, 367, 373, 383, 577])]
set_option maxRecDepth 10000 in
def lg64 : Large.chain 64 1417710523 1036818673 large64=true := by decide +kernel
theorem tail64 : ∀ q, 1036818673≤q → q≤1417710523 → Reach 64 q := Large.all_reach large64 lg64
end PrimeFourthCover
