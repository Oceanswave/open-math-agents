import ChebCountLift

namespace ChebCubic

/-- Sum of the products obtained by deleting each entry in turn. -/
def cof : List ℤ → ℤ
  | [] => 0
  | a::l => l.prod + a*cof l

def linear (l : List ℤ) : ℤ := (l.map (·-1)).sum

/-- Sum of (a-1)(b-1) over pairs of distinct positions. -/
def pairs : List ℤ → ℤ
  | [] => 0
  | a::l => (a-1)*linear l+pairs l

theorem product_truncation (l : List ℤ) (d : ℤ) (ha : ∀ a ∈ l, Int.ModEq d 1 a) :
    Int.ModEq d 1 l.prod ∧ Int.ModEq (d*d) (1+linear l) l.prod := by
  induction l with
  | nil => simp [linear]
  | cons a l ih =>
    have h := ha a (by simp)
    obtain ⟨one,two⟩ := ih (fun b hb => ha b (by simp [hb]))
    refine ⟨by simpa using h.mul one,?_⟩
    have v := (two.add_left (a-1)).trans (by
      convert ChebCountLift.linear_pair h one using 1; ring)
    simpa [linear,List.prod_cons] using (show Int.ModEq (d*d)
      (1+(a-1+linear l)) (a*l.prod) from by convert v using 1; ring)

theorem pair_div (l : List ℤ) (d : ℤ) (ha : ∀ a ∈ l, Int.ModEq d 1 a) :
    d*d ∣ pairs l := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    have rest b (hb : b ∈ l) := ha b (by simp [hb])
    have lin : d ∣ linear l := by
      change d ∣ (l.map (·-1)).sum
      apply List.dvd_sum
      intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact (rest c hc).dvd
    exact dvd_add (mul_dvd_mul (ha a (by simp)).dvd lin) (ih rest)

/-- Third-order constraint valid for an arbitrary list of factors congruent to one. -/
theorem expansion (l : List ℤ) (d : ℤ) (ha : ∀ a ∈ l, Int.ModEq d 1 a) :
    Int.ModEq (d^3) (pairs l) (((l.length:ℤ)-1)*l.prod-cof l+1) := by
  induction l with
  | nil => simp [pairs,cof]
  | cons a l ih =>
    have h := ha a (by simp)
    have rest b (hb : b ∈ l) := ha b (by simp [hb])
    let F : ℤ := ((l.length:ℤ)-1)*l.prod-cof l+1
    have old : Int.ModEq (d^3) (pairs l) F := ih rest
    have d3 : d*d ∣ d^3 := ⟨d, by ring⟩
    have dF : d*d ∣ F := by
      have sub := d3.trans old.dvd
      have v := dvd_add sub (pair_div l d rest)
      simpa only [sub_add_cancel] using v
    have x : d^3 ∣ (a-1)*F := by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using mul_dvd_mul h.dvd dF
    have y : d^3 ∣ (a-1)*(l.prod-(1+linear l)) := by
      simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
        mul_dvd_mul h.dvd (product_truncation l d rest).2.dvd
    apply Int.modEq_iff_dvd.mpr
    simp only [pairs,cof,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have all := dvd_add (dvd_add old.dvd x) y
    have eq : (F-pairs l + (a-1)*F) + (a-1)*(l.prod-(1+linear l)) =
        (((l.length:ℤ)+1-1)*(a*l.prod)-(l.prod+a*cof l)+1) - ((a-1)*linear l+pairs l) := by
      dsimp [F]; ring
    rwa [eq] at all

theorem complementary_sum {ι : Type*} (l : List ι) (a y : ι → ℤ) (T : ℤ)
    (h : ∀ i ∈ l, a i*y i=T) :
    T*cof (l.map a) = (l.map a).prod * (l.map y).sum := by
  induction l with
  | nil => simp [cof]
  | cons i l ih =>
    have old := ih (fun j hj => h j (by simp [hj]))
    have here := h i (by simp)
    simp only [List.map_cons,cof,List.prod_cons,List.sum_cons]
    linear_combination a i*old - (l.map a).prod*here

theorem cubic_count (l : List ℤ) (d t : ℤ)
    (ha : ∀ a ∈ l, Int.ModEq d 1 a) (hs : cof l = 1 - l.prod*t)
    (lifted : d*d ∣ (l.length:ℤ)+t-1) :
    Int.ModEq (d^3) (pairs l) ((l.length:ℤ)+t-1) := by
  have e := expansion l d ha
  have hT := (product_truncation l d ha).1
  have rem : d^3 ∣ ((l.length:ℤ)+t-1)*(l.prod-1) := by
    simpa only [pow_succ,pow_zero,one_mul] using mul_dvd_mul lifted hT.dvd
  have v := dvd_sub e.dvd rem
  apply Int.modEq_iff_dvd.mpr
  rw [hs] at v
  have eq : (((l.length:ℤ)-1)*l.prod-(1-l.prod*t)+1 - pairs l)
      - (((l.length:ℤ)+t-1)*(l.prod-1)) = (l.length:ℤ)+t-1 - pairs l := by ring
  rwa [eq] at v

end ChebCubic

namespace ChebCubic
open Finset ChebCountLift

noncomputable def factors (n : ℕ) := n.primeFactors.toList.map fun p => -sign n p*(p:ℤ)

/-- The individual signed prime residues give the next constraint modulo 12³. -/
theorem polynomial_cubic {n : ℕ} (hn : 1<n) (hc : ¬n.Prime)
    (h : ChebyshevCandidate n) (r : n%12=11) :
    ∃ t : ℤ, (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ))=1+(n:ℤ)*t ∧
      Int.ModEq 1728 (pairs (factors n)) ((n.primeFactors.card:ℤ)+t-1) := by
  let a (p : ℕ) := -sign n p*(p:ℤ)
  let y (p : ℕ) := sign n p*((n/p:ℕ):ℤ)
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  have per := fun (p : ℕ) (hp : p ∈ n.primeFactors) =>
    (OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h hp).imp And.left And.left
  have cong (p : ℕ) (hp : p ∈ n.primeFactors) : Int.ModEq 12 1 (a p) := by
    have t : Int.ModEq 3 1 (a p) := signed_three hn (by omega) hp per
    have f : Int.ModEq 4 1 (a p) := signed_four hn odd (by omega) hp per
    simp only [Int.ModEq] at t f ⊢; omega
  have alls (b : ℤ) (hb : b ∈ factors n) : Int.ModEq 12 1 b := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact cong p (by simpa using hp)
  have ab : |(factors n).prod| = (n:ℤ) := by
    change |(n.primeFactors.toList.map a).prod| = _
    rw [Finset.prod_map_toList,Finset.abs_prod]
    calc
      _ = ∏ p ∈ n.primeFactors, (p:ℤ) := by
        apply prod_congr rfl; intro p _
        dsimp [a,sign]; split <;> simp
      _ = _ := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq]
  have T : (factors n).prod = -(n:ℤ) := by
    rcases eq_or_eq_neg_of_abs_eq ab with eq|eq
    · have hh := (product_truncation (factors n) 12 alls).1
      rw [eq] at hh; simp only [Int.ModEq] at hh; omega
    · exact eq
  have hm (p : ℕ) (hp : p ∈ n.primeFactors.toList) : a p*y p= -(n:ℤ) := by
    have mem : p ∈ n.primeFactors := by simpa using hp
    have pr : (p:ℤ)*((n/p:ℕ):ℤ)=n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors mem)
    dsimp only [a,y,sign]; split <;> simp_all
  obtain ⟨t,ht,_,_,lift⟩ := polynomial_quotient hn hc h
  have comp := complementary_sum n.primeFactors.toList a y (-(n:ℤ)) hm
  change -(n:ℤ)*cof (factors n) = (factors n).prod*(n.primeFactors.toList.map y).sum at comp
  rw [T,Finset.sum_map_toList] at comp
  change -(n:ℤ)*cof (factors n) = -(n:ℤ)*(∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ)) at comp
  rw [ht] at comp
  have cn := mul_left_cancel₀ (neg_ne_zero.mpr (by omega : (n:ℤ) ≠ 0)) comp
  have len : (factors n).length = n.primeFactors.card := by simp [factors]
  have hd := (lift r).dvd
  have dz : (12:ℤ)*12 ∣ ((factors n).length:ℤ)+t-1 := by rw [len]; omega
  have ans := cubic_count (factors n) 12 t alls (by rw [cn,T]; ring) dz
  rw [len] at ans
  exact ⟨t,ht,ans⟩

#print axioms polynomial_cubic
end ChebCubic
