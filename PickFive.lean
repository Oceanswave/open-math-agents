import SieveFour
namespace PowerfulEuclid.Five
open Finset
def Good (p : ℕ) : Prop := p.Prime ∧ p%8=1

private theorem five_list (l : List ℕ) (h : l.length=5) : ∃ a b c d e,l=[a,b,c,d,e] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  rcases l with _|⟨d,l⟩
  · simp at h
  rcases l with _|⟨e,l⟩
  · simp at h
  rcases l with _|⟨f,l⟩
  · exact ⟨a,b,c,d,e,rfl⟩
  · simp at h

theorem pick {b : ℕ} (many : 5≤b.primeFactors.card) (allp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d e f, Good a ∧ Good c ∧ Good d ∧ Good e ∧
      a<c ∧ c<d ∧ d<e ∧ e<f ∧ a*c*d*e*f∣b := by
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq many
  let l:=s.sort (·≤·)
  have len : l.length=5 := by simpa [l] using size
  obtain ⟨a,c,d,e,f,split⟩ := five_list l len
  have ordered : l.Pairwise (·≤·) := s.pairwise_sort _
  have unique : l.Nodup := s.sort_nodup _
  have lt : l.Pairwise (·<·) := by
    have pair := ordered.and unique
    exact pair.imp (fun w => lt_of_le_of_ne w.1 w.2)
  rw [split] at lt
  have ga (v : ℕ) (hv : v∈[a,c,d,e,f]) : Good v := by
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
  refine ⟨a,c,d,e,f,ga a (by simp),ga c (by simp),ga d (by simp),ga e (by simp),?_,?_,?_,?_,?_⟩
  · tauto
  · tauto
  · tauto
  · tauto
  · simpa [Nat.mul_assoc] using subdv

private theorem early (i : Fin 73) (g : Good i.val) : i.val=17 ∨ i.val=41 := by
  have h : ∀ x : Fin 73,x.val.Prime → x.val%8=1 → x.val=17 ∨ x.val=41 := by decide +kernel
  exact h i g.1 g.2

theorem bound {b a c d e f : ℕ} (pos : 0<b) (bound : b≤30071232849)
    (ha : Good a) (hc : Good c) (hd : Good d) (ac : a<c) (cd : c<d) (de : d<e) (ef : e<f)
    (dv : a*c*d*e*f∣b) : e≤800 ∧ a*c*d*e*e≤30071232849 := by
  have amin : 17≤a := by
    by_contra! tiny
    obtain h|h := early ⟨a,by omega⟩ ha <;> change a=_ at h <;> omega
  have cmin : 41≤c := by
    by_contra! tiny
    obtain h|h := early ⟨c,by omega⟩ hc <;> change c=_ at h <;> omega
  have dmin : 73≤d := by
    by_contra! tiny
    obtain h|h := early ⟨d,by omega⟩ hd <;> change d=_ at h <;> omega
  have max := (Nat.le_of_dvd pos dv).trans bound
  refine ⟨?_,(Nat.mul_le_mul_left _ ef.le).trans max⟩
  by_contra! bad
  have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul amin cmin) dmin)
    (show 801≤e by omega)) (show 801≤f by omega)
  omega
end PowerfulEuclid.Five
