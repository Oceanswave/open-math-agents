import PickFive
namespace PowerfulEuclid.Four
open Finset PowerfulEuclid.Five
private theorem four_list (l : List ℕ) (h : l.length=4) : ∃ a b c d,l=[a,b,c,d] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  rcases l with _|⟨d,l⟩
  · simp at h
  rcases l with _|⟨f,l⟩
  · exact ⟨a,b,c,d,rfl⟩
  · simp at h

theorem pick {b : ℕ} (many : 4≤b.primeFactors.card) (allp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d e, Good a ∧ Good c ∧ Good d ∧
      a<c ∧ c<d ∧ d<e ∧ a*c*d*e∣b := by
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq many
  let l:=s.sort (·≤·)
  have len : l.length=4 := by simpa [l] using size
  obtain ⟨a,c,d,e,split⟩ := four_list l len
  have ordered : l.Pairwise (·≤·) := s.pairwise_sort _
  have unique : l.Nodup := s.sort_nodup _
  have lt : l.Pairwise (·<·) := by
    have pair := ordered.and unique
    exact pair.imp (fun w => lt_of_le_of_ne w.1 w.2)
  rw [split] at lt
  have ga (v : ℕ) (hv : v∈[a,c,d,e]) : Good v := by
    have vv : v∈s := by simpa [l] using (show v∈l from split ▸ hv)
    exact ⟨Nat.prime_of_mem_primeFactors (sub vv),allp v (sub vv)⟩
  have subdv : (∏ p∈s,p)∣b := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd b)
  have eq : (∏ p∈s,p)=l.prod := by
    have n := List.prod_toFinset id unique
    simpa [l] using n
  rw [eq,split] at subdv
  simp only [List.prod_cons,List.prod_nil,mul_one] at subdv
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq, and_true,List.Pairwise.nil] at lt
  refine ⟨a,c,d,e,ga a (by simp),ga c (by simp),ga d (by simp),?_,?_,?_,?_⟩
  · tauto
  · tauto
  · tauto
  · simpa [Nat.mul_assoc] using subdv

private theorem early (i : Fin 41) (g : Good i.val) : i.val=17 := by
  have h : ∀ x : Fin 41,x.val.Prime → x.val%8=1 → x.val=17 := by decide +kernel
  exact h i g.1 g.2

theorem bounds {b a c d e : ℕ} (pos : 0<b) (cap : b≤30071232849)
    (ha : Good a) (hc : Good c) (ac : a<c) (cd : c<d) (de : d<e) (dv : a*c*d*e∣b) :
    d≤6569 ∧ a*c*d*d≤30071232849 := by
  have amin : 17≤a := by
    by_contra! small
    have := early ⟨a,by omega⟩ ha
    change a=17 at this; omega
  have cmin : 41≤c := by
    by_contra! small
    have := early ⟨c,by omega⟩ hc
    change c=17 at this;omega
  have max := (Nat.le_of_dvd pos dv).trans cap
  refine ⟨?_,(Nat.mul_le_mul_left _ de.le).trans max⟩
  by_contra! large
  have impossible := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul amin cmin)
    (show 6570≤d by omega)) (show 6570≤e by omega)
  omega

def primes : List ℕ := (List.range 6570).filter fun p => (p%8==1) && decide p.Prime
private theorem listed {x : ℕ} (good : Good x) (h : x≤6569) : x∈primes := by
  simp [primes,List.mem_range,good.1,good.2,show x<6570 by omega]

def cores (xs : List ℕ) (cap : ℕ) : List ℕ := xs.flatMap fun a =>
  if a^4>cap then [] else xs.flatMap fun b =>
    if a≥b || a*b^3>cap then [] else xs.filterMap fun c =>
      if b<c ∧ a*b*c*c≤cap then some (a*b*c) else none

theorem core_mem {a b c cap : ℕ} {xs : List ℕ} (ha : a∈xs) (hb : b∈xs) (hc : c∈xs)
    (ab : a<b) (bc : b<c) (max : a*b*c*c≤cap) : a*b*c∈cores xs cap := by
  have orig (v w x y : ℕ) (h₁ : v≤a) (h₂ : w≤b) (h₃ : x≤c) (h₄ : y≤c) : v*w*x*y≤cap :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄).trans max
  have aa : a^4≤cap := by simpa only [pow_succ,pow_zero,one_mul] using orig a a a a le_rfl ab.le (ab.trans bc).le (ab.trans bc).le
  have bb : a*b^3≤cap := by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using orig a b b b le_rfl le_rfl bc.le bc.le
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [not_lt_of_ge aa,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge bb,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨c,hc,by simp [bc,max]⟩

theorem selected {b : ℕ} (many : 4≤b.primeFactors.card) (pos : 0<b) (cap : b≤30071232849)
    (mod8 : ∀ p∈b.primeFactors,p%8=1) : ∃ D∈cores primes 30071232849,D∣b := by
  obtain ⟨a,c,d,e,ha,hc,hd,ac,cd,de,dv⟩ := pick many mod8
  obtain ⟨small,top⟩ := bounds pos cap ha hc ac cd de dv
  exact ⟨a*c*d,core_mem (listed ha (by omega)) (listed hc (by omega)) (listed hd small) ac cd top,(dvd_mul_right _ _).trans dv⟩
end PowerfulEuclid.Four
