import OMAStatements.S_oeis_a397219

namespace PascalGrowth
open OMA.S_oeis_a397219

private def valid (l : List ℕ) (n k m : ℕ) : Prop :=
  1 ≤ m ∧ m ∉ l ∧
    (k < n → 1 < Nat.gcd m (l.getD (idx (n-1) k) 0)) ∧
    (0 < k → 1 < Nat.gcd m (l.getD (idx (n-1) (k-1)) 0) ∧
      1 < Nat.gcd m (l.getD (idx n (k-1)) 0))

private theorem next_le {l n k m} (h : valid l n k m) : next l n k ≤ m :=
  Nat.sInf_le (s := {m | valid l n k m}) h

private theorem next_valid {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a) (n k : ℕ) :
    valid l n k (next l n k) := by
  apply Nat.sInf_mem (s := {m | valid l n k m})
  let m := (l.sum+2)*l.prod
  have pp := List.prod_pos (s := l) (fun a ha => by have := hl a ha; omega)
  have big : l.sum+2 ≤ m := Nat.le_mul_of_pos_right _ pp
  have get (i : ℕ) : 1 < Nat.gcd m (l.getD i 0) := by
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hx := List.getElem_mem hi
      have dv : l[i] ∣ m := dvd_mul_of_dvd_right (List.dvd_prod hx) _
      rw [Nat.gcd_eq_right dv]
      exact hl _ hx
    · rw [List.getD_eq_default _ _ (by omega), Nat.gcd_zero_right]
      omega
  exact ⟨m, by omega, fun hm => by have := List.le_sum_of_mem hm; omega,
    fun _ => get _, fun _ => ⟨get _, get _⟩⟩

private noncomputable def entry (N : ℕ) := if N=0 then 2 else next (build N) (row N) (col N)

private theorem build_succ (N : ℕ) : build (N+1) = build N ++ [entry N] := rfl

private theorem length_build (N : ℕ) : (build N).length=N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [build_succ, ih]

private theorem positive_row {N : ℕ} (h : 0 < N) : 0 < row N := by
  exact Nat.le_findGreatest (m := 1) (by omega) (by dsimp; omega)

private theorem entries_large (N : ℕ) : ∀ x ∈ build N, 2 ≤ x := by
  induction N with
  | zero => simp [build]
  | succ N ih =>
    rw [build_succ]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih _ hx
    · obtain rfl := List.mem_singleton.mp hx
      show 2 ≤ entry N
      exact (by
        by_cases hz : N=0
        · simp [entry,hz]
        · simp only [entry,if_neg hz]
          have v := next_valid ih (row N) (col N)
          have hr := positive_row (Nat.pos_of_ne_zero hz)
          by_contra! hc
          have eq : next (build N) (row N) (col N)=1 := by have := v.1; omega
          by_cases hk : col N < row N
          · have ha := v.2.2.1 hk; simp [eq] at ha
          · have ha := (v.2.2.2 (by omega)).1; simp [eq] at ha)

private theorem tri_step (n : ℕ) : idx (n+1) 0 = idx n 0 + (n+1) := by
  unfold idx
  have e : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  omega

private theorem tri_mono : StrictMono (fun n => idx n 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_step]
  omega

private theorem start_le (N : ℕ) : idx (row N) 0 ≤ N := by
  by_cases hz : row N = 0
  · simp [hz,idx]
  · exact (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest _ N = row N from rfl)).2.1 hz

private theorem col_ident (N : ℕ) : idx (row N) 0 + col N = N := by
  have := start_le N
  simp only [idx, Nat.add_zero, col] at *
  omega

private theorem col_le (N : ℕ) : col N ≤ row N := by
  have lb (n : ℕ) : n ≤ idx n 0 := tri_mono.id_le n
  have h := col_ident N
  by_contra! hn
  have a : idx (row N + 1) 0 ≤ N := by rw [tri_step]; omega
  have b : row N+1 ≤ row N := Nat.le_findGreatest (le_trans (lb _) a) a
  omega

private theorem upper_index {N : ℕ} (h : col N < row N) : idx (row N-1) (col N) < N := by
  have h1 := col_ident N
  have hz : row N-1+1=row N := by omega
  have h2 := tri_step (row N-1)
  rw [hz] at h2
  have add (n k : ℕ) : idx n k = idx n 0 + k := by simp [idx]
  rw [add]
  omega

private theorem diagonal_indices {N : ℕ} (h : 0 < col N) :
    idx (row N-1) (col N-1) < N ∧ idx (row N) (col N-1) < N := by
  have h1 := col_ident N
  have hc := col_le N
  have hz : row N-1+1=row N := by omega
  have h2 := tri_step (row N-1)
  rw [hz] at h2
  have add (n k : ℕ) : idx n k = idx n 0 + k := by simp [idx]
  rw [add,add (row N)]
  omega

private def compatible (N d : ℕ) : Prop :=
  (col N < row N → 1 < Nat.gcd d ((build N).getD (idx (row N-1) (col N)) 0)) ∧
  (0 < col N → 1 < Nat.gcd d ((build N).getD (idx (row N-1) (col N-1)) 0) ∧
    1 < Nat.gcd d ((build N).getD (idx (row N) (col N-1)) 0))

private theorem map_compatible {N d e : ℕ} (h : compatible N d)
    (f : ∀ x ∈ build N, 1 < d.gcd x → 1 < e.gcd x) : compatible N e := by
  have hx (i : ℕ) (hi : i < N) : (build N).getD i 0 ∈ build N := by
    have hh : i < (build N).length := by simpa [length_build] using hi
    rw [List.getD_eq_getElem _ _ hh]
    exact List.getElem_mem hh
  exact ⟨fun hk => f _ (hx _ (upper_index hk)) (h.1 hk), fun hk =>
    ⟨f _ (hx _ (diagonal_indices hk).1) (h.2 hk).1,
     f _ (hx _ (diagonal_indices hk).2) (h.2 hk).2⟩⟩

private theorem extend_factor {N d : ℕ} (hd : 0 < d) (h : compatible N d)
    {t : ℕ} (ht : 0 < t) : compatible N (t*d) := by
  apply map_compatible h
  intro x _ hx
  have dv : d.gcd x ∣ (t*d).gcd x := Nat.dvd_gcd
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  exact lt_of_lt_of_le hx (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hd)) dv)

private theorem entry_valid {N : ℕ} (hn : 0 < N) :
    valid (build N) (row N) (col N) (entry N) := by
  simpa [entry, Nat.ne_of_gt hn] using next_valid (entries_large N) (row N) (col N)

private theorem greedy_min {N m : ℕ} (hn : 0 < N) (hm : 0 < m) (fresh : m ∉ build N)
    (hc : compatible N m) : entry N ≤ m := by
  simp only [entry, if_neg (Nat.ne_of_gt hn)]
  exact next_le ⟨hm, fresh, hc⟩

private theorem initial_factor {N q s : ℕ} (hn : 0 < N) (hq : Nat.Prime q)
    (fresh : ∀ x ∈ build N, ¬q ∣ x) (he : entry N = q*s) :
    compatible N s := by
  have he' : compatible N (q*s) := he ▸ (entry_valid hn).2.2
  apply map_compatible he'
  intro x hx h
  rwa [(hq.coprime_iff_not_dvd.mpr (fresh x hx)).gcd_mul_left_cancel s] at h

/-- At the first introduction of q all the lower multiples of its cofactor are already used. -/
theorem earlier_progression {N q s : ℕ} (hn : 0 < N) (hq : Nat.Prime q)
    (fresh : ∀ x ∈ build N, ¬q ∣ x) (he : a (N+1) = q*s) :
    ∀ t, 0 < t → t < q → t*s ∈ build N := by
  have ea : a (N+1) = entry N := by
    simp [a,build_succ,length_build]
  have e := ea.symm.trans he
  have hp := (entry_valid hn).1
  rw [e] at hp
  have hs : 0 < s := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hp
  intro t ht hlt
  by_contra no
  have bound := greedy_min hn (Nat.mul_pos ht hs) no
    (extend_factor hs (initial_factor hn hq fresh e) ht)
  rw [e] at bound
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hs)) bound

/-- The cofactor of a newly introduced prime is the least positive compatible candidate,
even allowing already used candidates. -/
theorem least_cofactor {N q s : ℕ} (hn : 0 < N) (hq : Nat.Prime q)
    (fresh : ∀ x ∈ build N, ¬q ∣ x) (he : a (N+1)=q*s) :
    ∀ d, 0 < d → compatible N d → s ≤ d := by
  have ea : a (N+1) = entry N := by
    simp [a,build_succ,length_build]
  intro d hd hc
  have new : q*d ∉ build N := fun hx => fresh _ hx (dvd_mul_right _ _)
  have bound := greedy_min hn (Nat.mul_pos hq.pos hd) new (extend_factor hd hc hq.pos)
  rw [ea.symm.trans he] at bound
  exact Nat.le_of_mul_le_mul_left bound hq.pos

/-- Divisor introductions are ordered. This also bounds each first prime by the
number of earlier entries plus one. -/
theorem smaller_divisors_already_present {N q s : ℕ} (hn : 0 < N) (hq : Nat.Prime q)
    (fresh : ∀ x ∈ build N, ¬q ∣ x) (he : a (N+1)=q*s) :
    ∀ t, 0 < t → t < q → ∃ x ∈ build N, t ∣ x :=
  fun t ht hlt => ⟨t*s, earlier_progression hn hq fresh he t ht hlt, dvd_mul_right _ _⟩

private theorem edge_compatible {N : ℕ} (hn : 0 < N) (hk : col N=0) (d : ℕ) :
    compatible N d ↔ 1 < d.gcd ((build N).getD (idx (row N-1) 0) 0) := by
  have hr := positive_row hn
  simp [compatible,hk,hr]

/-- On the left edge the cofactor is exactly the least prime factor of the
previous left edge entry. -/
theorem left_edge_cofactor {N q s : ℕ} (hn : 0 < N) (hk : col N=0) (hq : Nat.Prime q)
    (fresh : ∀ x ∈ build N, ¬q ∣ x) (he : a (N+1)=q*s) :
    s = ((build N).getD (idx (row N-1) 0) 0).minFac := by
  let x := (build N).getD (idx (row N-1) 0) 0
  have hi : idx (row N-1) 0 < (build N).length := by
    have bound := upper_index (N:=N) (show col N < row N by rw [hk]; exact positive_row hn)
    simpa [hk,length_build] using bound
  have mem : x ∈ build N := by
    dsimp [x]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hx := entries_large N x mem
  have hprime := Nat.minFac_prime (show x≠1 by omega)
  have ea : a (N+1) = entry N := by simp [a, build_succ, length_build]
  have hsc := (edge_compatible hn hk s).mp (initial_factor hn hq fresh (ea.symm.trans he))
  change 1 < s.gcd x at hsc
  apply le_antisymm
  · apply least_cofactor hn hq fresh he _ hprime.pos
    apply (edge_compatible hn hk _).mpr
    change 1 < x.minFac.gcd x
    rw [Nat.gcd_eq_left (Nat.minFac_dvd x)]
    exact hprime.one_lt
  · have hd := Nat.dvd_trans (Nat.minFac_dvd (s.gcd x)) (Nat.gcd_dvd_right s x)
    have prime := Nat.minFac_prime (show s.gcd x ≠ 1 by omega)
    have first := Nat.minFac_le_of_dvd prime.two_le hd
    have pos : 0 < s := by
      by_contra! h
      have zero : s=0 := by omega
      have ev := (entry_valid hn).1
      simp [← ea,he,zero] at ev
    exact le_trans first (Nat.le_of_dvd pos
      (Nat.dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left s x)))

private theorem mem_iff_entry (N x : ℕ) : x ∈ build N ↔ ∃ i < N, entry i=x := by
  induction N with
  | zero => simp [build]
  | succ n ih =>
    rw [build_succ,List.mem_append,ih]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨i,hi,e⟩|eq)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, eq.symm⟩
    · rintro ⟨i,hi,e⟩
      by_cases h : i=n
      · exact .inr (h ▸ e.symm)
      · exact .inl ⟨i, by omega, e⟩

private theorem entry_injective : Function.Injective entry := by
  have ne (i j : ℕ) (h : i < j) : entry i ≠ entry j := by
    intro eq
    exact (entry_valid (N:=j) (by omega)).2.1 ((mem_iff_entry j _).2 ⟨i,h,eq⟩)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h eq).elim
  · exact h
  · exact (ne j i h eq.symm).elim

private theorem get_is_entry (i N : ℕ) (h : i < N) : (build N).getD i 0=entry i := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [build_succ]
    by_cases hi : i < n
    · rw [List.getD_append _ _ _ _ (by simpa [length_build] using hi)]
      exact ih hi
    · have he : i=n := by omega
      subst i
      simp [length_build]

private theorem edge_row (n : ℕ) : row (idx n 0)=n := by
  apply Nat.findGreatest_eq_iff.mpr
  exact ⟨tri_mono.id_le n, fun _ => le_rfl, fun k hk _ => not_le.mpr (tri_mono hk)⟩

private theorem edge_col (n : ℕ) : col (idx n 0)=0 := by unfold col; rw [edge_row]; simp [idx]

private noncomputable def edge (n : ℕ) := entry (idx n 0)

private theorem edge_mem (n : ℕ) : edge n ∈ build (idx n 0+1) :=
  (mem_iff_entry _ _).2 ⟨_,by omega,rfl⟩

private theorem edge_large (n : ℕ) : 2 ≤ edge n := entries_large _ _ (edge_mem n)

private theorem edge_tends : ∀ b : ℕ, ∃ t : ℕ, ∀ n ≥ t, b < edge n := by
  have inj : Function.Injective edge := entry_injective.comp tri_mono.injective
  have tend := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at tend
  intro b
  exact Filter.eventually_atTop.mp (tend.eventually (Filter.eventually_gt_atTop b))

private theorem edge_rule (n : ℕ) :
    1 < (edge (n+1)).gcd (edge n) ∧
    ∀ m, 0 < m → m ∉ build (idx (n+1) 0) → 1 < m.gcd (edge n) → edge (n+1) ≤ m := by
  let N := idx (n+1) 0
  have pos : 0 < N := by dsimp [N]; rw [tri_step]; omega
  have prev : (build N).getD (idx (row N-1) 0) 0=edge n := by
    simp only [N,edge_row,Nat.add_one_sub_one,edge]
    exact get_is_entry _ _ (tri_mono (Nat.lt_succ_self n))
  have ec := edge_compatible pos (edge_col (n+1))
  constructor
  · have e := (ec (entry N)).mp (entry_valid pos).2.2
    rwa [prev] at e
  · intro m hm hf hc
    apply greedy_min pos hm hf
    apply (ec m).mpr
    rwa [prev]

/-- Quantitative left-edge consequence. Every v > 0 divides entries of arbitrarily large size.
The proof uses @7fff-zip's left-edge idea. A single uniform multiplier handles both cases. -/
theorem unbounded_multiples (v K : ℕ) (hv : 0 < v) :
    ∃ i : ℕ, 1 ≤ i ∧ K < a i ∧ v ∣ a i := by
  by_contra no
  have all (i : ℕ) (hd : v ∣ entry i) : entry i ≤ K := by
    have ea : a (i+1)=entry i := by simp [a,build_succ,length_build]
    by_contra! hc
    exact no ⟨i+1,by omega,ea ▸ hc,ea ▸ hd⟩
  let C := (K+1)*v
  have cp : 0 < C := Nat.mul_pos (by omega) hv
  have ck : K < C := lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_mul_of_pos_right _ hv)
  have bound (n : ℕ) : edge (n+1) ≤ C*(edge n).minFac := by
    let r := (edge n).minFac
    have rp := Nat.minFac_prime (show edge n ≠1 by have := edge_large n; omega)
    have mpos : 0 < C*r := Nat.mul_pos cp rp.pos
    apply (edge_rule n).2 _ mpos
    · intro hm
      obtain ⟨i,_,eq⟩ := (mem_iff_entry _ _).mp hm
      have dv : v ∣ C*r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hk : C*r ≤ K := eq ▸ (all i (eq.symm ▸ dv))
      exact (not_le_of_gt ck) ((Nat.le_mul_of_pos_right C rp.pos).trans hk)
    · have d : r ∣ (C*r).gcd (edge n) := Nat.dvd_gcd (dvd_mul_left _ _) (Nat.minFac_dvd _)
      exact lt_of_lt_of_le rp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mpos) d)
  obtain ⟨T,hT⟩ := edge_tends (C*C)
  have large (n : ℕ) (hn : T ≤ n) : C < (edge n).minFac := by
    have h := hT (n+1) (by omega)
    have b := bound n
    by_contra! small
    have := Nat.mul_le_mul_left C small
    omega
  have eventually_prime (n : ℕ) (hn : T ≤ n) : Nat.Prime (edge (n+1)) := by
    let g := (edge (n+1)).gcd (edge n)
    have hg : 1 < g := (edge_rule n).1
    let p := g.minFac
    have pp : Nat.Prime p := Nat.minFac_prime (by omega : g≠1)
    have pd : p ∣ edge (n+1) := Nat.dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have pd' : p ∣ edge n := Nat.dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    obtain ⟨t,ht⟩ := pd
    have low := Nat.minFac_le_of_dvd pp.two_le pd'
    have bt := (bound n).trans (Nat.mul_le_mul_left C low)
    rw [ht,Nat.mul_comm C p] at bt
    have tc := Nat.le_of_mul_le_mul_left bt pp.pos
    have teq : t=1 := by
      by_contra ne
      have tp := Nat.minFac_prime ne
      have td : t.minFac ∣ edge (n+1) := ht ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd t) p
      have lo := Nat.minFac_le_of_dvd tp.two_le td
      have nt : 0 < t := by by_contra! hz; have := edge_large (n+1); simp [show t=0 by omega] at ht; omega
      have up := Nat.le_of_dvd nt (Nat.minFac_dvd t)
      have big := large (n+1) (by omega)
      omega
    simpa [ht,teq] using pp
  let n := T+1
  have p1 : Nat.Prime (edge n) := eventually_prime T le_rfl
  have p2 := eventually_prime n (by dsimp [n]; omega)
  have share := (edge_rule n).1
  have hd : edge n ∣ edge (n+1) := by
    by_contra hx
    have co := p1.coprime_iff_not_dvd.mpr hx
    rw [Nat.gcd_comm, co.gcd_eq_one] at share
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq p1 p2).mp hd
  have inj : Function.Injective edge := entry_injective.comp tri_mono.injective
  have absurd := inj eq
  omega

/-- Every odd prime has a first entrance, with a full progression in the earlier triangle
and a cofactor characterized solely by that cell's neighbours. -/
theorem prime_entrance (q : ℕ) (hq : Nat.Prime q) (odd : 2 < q) :
    ∃ N s : ℕ, 0 < N ∧ a (N+1)=q*s ∧
    (∀ x ∈ build N, ¬q ∣ x) ∧
    (∀ t, 0 < t → t < q → t*s ∈ build N) ∧
    (∀ d, 0 < d → compatible N d → s ≤ d) := by
  classical
  obtain ⟨i,hi,_,hd⟩ := unbounded_multiples q 0 hq.pos
  have ex : ∃ j, q ∣ entry j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    exact ⟨j,by simpa [a,build_succ,length_build] using hd⟩
  let N := Nat.find ex
  have dv : q ∣ entry N := Nat.find_spec ex
  have hn : 0 < N := by
    by_contra! h
    have e : N=0 := by omega
    have b : entry N=2 := by simp [e,entry]
    rw [b] at dv
    exact (not_le_of_gt odd) (Nat.le_of_dvd (by decide) dv)
  obtain ⟨s,hs⟩ := dv
  have he : a (N+1)=q*s := by simpa [a,build_succ,length_build] using hs
  have fresh : ∀ x ∈ build N, ¬q ∣ x := by
    intro x hx hxq
    obtain ⟨j,hj,rfl⟩ := (mem_iff_entry _ _).mp hx
    exact Nat.find_min ex hj hxq
  exact ⟨N,s,hn,he,fresh,earlier_progression hn hq fresh he,least_cofactor hn hq fresh he⟩

end PascalGrowth
#print axioms PascalGrowth.prime_entrance
#print axioms PascalGrowth.unbounded_multiples
#print axioms PascalGrowth.left_edge_cofactor
