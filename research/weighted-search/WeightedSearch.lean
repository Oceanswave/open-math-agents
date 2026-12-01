import OMAStatements.S_mo_80267

open OMA.S_mo_80267

namespace WeightedSearch

/-- Balanced search on at most 2^(h+1)-1 integers uses at most h questions. -/
theorem balanced (h a b : ℕ) (ha : 0 < a) (size : b+2 ≤ a+2^(h+1)) :
    ∃ t : Strategy, Valid a b t ∧ cost t ≤ h*b := by
  induction h generalizing a b with
  | zero =>
    refine ⟨.leaf,?_,by simp [cost]⟩
    change b ≤ a
    norm_num at size
    omega
  | succ h ih =>
    let D := 2^(h+1)
    have pos : 0 < D := pow_pos (by decide) _
    have big : b+2 ≤ a+D*2 := by simpa only [D,pow_succ 2 (h+1)] using size
    by_cases small : b+2 ≤ a+D
    · obtain ⟨t,hv,hc⟩ := ih a b ha small
      exact ⟨t,hv,hc.trans (Nat.mul_le_mul_right b (by omega))⟩
    let p := a+D-1
    have ap : a ≤ p := by dsimp [p]; omega
    have pb : p ≤ b := by dsimp [p]; omega
    obtain ⟨l,hl,cl⟩ := ih a (p-1) ha (by change p-1+2 ≤ a+D; dsimp [p];omega)
    obtain ⟨r,hr,cr⟩ := ih (p+1) b (by omega) (by change b+2 ≤ p+1+D;dsimp [p];omega)
    refine ⟨.guess p l r,⟨ap,pb,hl,hr⟩,?_⟩
    have left := cl.trans (Nat.mul_le_mul_left h (show p-1 ≤ b by omega))
    change p+max (cost l) (cost r) ≤ (h+1)*b
    rw [Nat.succ_mul]
    omega

/-- A high suffix of 2^h possible answers forces a path costing at least h*x.
Questions below x cannot separate any of the retained answers. -/
theorem suffix_lower (t : Strategy) {a b x y h : ℕ} (v : Valid a b t)
    (ax : a ≤ x) (yb : y ≤ b) (size : x+2^h ≤ y+1) : h*x ≤ cost t := by
  induction t generalizing a b x y h with
  | leaf =>
    change b ≤ a at v
    cases h with
    | zero => simp
    | succ h =>
      have powpos : 0 < 2^h := pow_pos (by decide) _
      rw [pow_succ] at size
      omega
  | guess p l r il ir =>
    obtain ⟨ap,pb,vl,vr⟩ := v
    change h*x ≤ p+max (cost l) (cost r)
    by_cases low : p < x
    · have := ir vr (show p+1 ≤ x by omega) yb size
      omega
    by_cases high : y < p
    · have := il vl ax (show y ≤ p-1 by omega) size
      omega
    cases h with
    | zero => simp
    | succ h =>
      rw [pow_succ] at size
      rw [Nat.succ_mul]
      by_cases left : x+2^h ≤ p
      · have := il (x:=x) (y:=p-1) (h:=h) vl ax le_rfl (by omega)
        omega
      · have := ir (x:=p+1) (y:=y) (h:=h) vr le_rfl yb (by omega)
        have mul := Nat.mul_le_mul_left h (show x ≤ p+1 by omega)
        omega

/-- At most h*n cost suffices for the initial interval whenever n ≤ h*2^h.
The first pivot removes a complete high block of 2^h answers. -/
theorem block_upper (h n : ℕ) (hh : 0 < h) (size : n ≤ h*2^h) :
    ∃ t : Strategy, Valid 1 n t ∧ cost t ≤ h*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let D := 2^h
    have Dpos : 0 < D := pow_pos (by decide) _
    have cap : n ≤ h*D := size
    by_cases small : n < D
    · apply balanced h 1 n (by decide)
      rw [pow_succ]
      change n+2 ≤ 1+D*2
      omega
    let p := n+1-D
    have hp : 1 ≤ p := by dsimp [p];omega
    have pb : p ≤ n := by dsimp [p];omega
    have split : p-1+D = n := by dsimp [p];omega
    obtain ⟨l,vl,cl⟩ := ih (p-1) (by omega) (by omega)
    obtain ⟨r,vr,cr⟩ := balanced (h-1) (p+1) n (by omega) (by
      rw [Nat.sub_add_cancel hh]
      change n+2 ≤ p+1+D
      omega)
    refine ⟨.guess p l r,⟨hp,pb,vl,vr⟩,?_⟩
    have sum : h*(p-1)+h*D = h*n := by rw [← Nat.mul_add,split]
    have down : (h-1)*n+n = h*n := by rw [← Nat.succ_mul,show (h-1).succ = h by omega]
    change p+max (cost l) (cost r) ≤ h*n
    omega

/-- The same h gives a lower and an upper bound on the optimal cost. -/
theorem sandwich {h n : ℕ} (hh : 0<h) (fits : 2^h ≤ n) (cap : n ≤ h*2^h) :
    ∃ t : Strategy, IsOptimal n t ∧ h*(n+1-2^h) ≤ cost t ∧ cost t ≤ h*n := by
  obtain ⟨u,vu,cu⟩ := block_upper h n hh cap
  let P (k : ℕ) := ∃ s : Strategy, Valid 1 n s ∧ cost s = k
  have ex : ∃ k, P k := ⟨_,u,vu,rfl⟩
  classical
  obtain ⟨t,vt,ct⟩ := Nat.find_spec ex
  have opt : IsOptimal n t := ⟨vt,fun s vs => ct ▸ (Nat.find_min' ex (show P (cost s) from ⟨s,vs,rfl⟩))⟩
  refine ⟨t,opt,?_,(opt.2 u vu).trans cu⟩
  apply suffix_lower (a:=1) (b:=n) (y:=n) t vt (by omega) le_rfl (by omega)

private theorem cutoff {n : ℕ} (hn : 16 ≤ n) : ∃ k : ℕ,
    2 ≤ k ∧ k*2^k < n ∧ n ≤ (k+1)*2^(k+1) := by
  let P (h : ℕ) := n ≤ h*2^h
  have ex : ∃ h, P h := ⟨n,Nat.le_mul_of_pos_right n (pow_pos (by decide) _)⟩
  let h := Nat.find ex
  have cap : n ≤ h*2^h := Nat.find_spec ex
  have three : 3 ≤ h := by
    by_contra! small
    have powbd := Nat.pow_le_pow_right (by decide : 0<2) (show h ≤ 2 by omega)
    have prod := Nat.mul_le_mul (show h ≤ 2 by omega) powbd
    norm_num at prod
    omega
  use h-1
  have pred : h-1 < Nat.find ex := by change h-1 < h;omega
  have fail := Nat.find_min ex pred
  change ¬n ≤ (h-1)*2^(h-1) at fail
  simpa [show h-1+1=h by omega] using
    (show 2 ≤ h-1 ∧ (h-1)*2^(h-1) < n ∧ n ≤ h*2^h from ⟨by omega,by omega,cap⟩)

/-- For n ≥ 16 the cost per possible answer lies within 3 of
log₂ n − log₂(log₂ n). -/
theorem two_term {n : ℕ} (hn : 16 ≤ n) :
    ∃ t : Strategy, IsOptimal n t ∧
      |(cost t : ℝ)/n - (Real.logb 2 n - Real.logb 2 (Real.logb 2 n))| ≤ 3 := by
  obtain ⟨k,hk,prev,cap⟩ := cutoff hn
  let h := k+1
  have power : 2^h = 2^k*2 := pow_succ ..
  have fits : 2^h ≤ n := by
    have := Nat.mul_le_mul_right (2^k) hk
    rw [power];omega
  obtain ⟨t,opt,low,high⟩ := sandwich (h:=h) (by dsimp [h];omega) fits cap
  refine ⟨t,opt,?_⟩
  let N : ℝ := n
  let H : ℝ := h
  let D : ℝ := 2^h
  let T := Real.logb 2 N
  have npos : 0<N := by dsimp [N];exact_mod_cast (show 0<n by omega)
  have hpos : 0<H := by dsimp [H,h];positivity
  have dpos : 0<D := by dsimp [D];positivity
  have hdn : N ≤ H*D := by dsimp [N,H,D,h];exact_mod_cast cap
  have dn : D ≤ N := by dsimp [D,N];exact_mod_cast fits
  have hcap : H*D ≤ 3*N := by
    have aux : (k+1)*2^(k+1) ≤ 3*(k*2^k) := by
      rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (2^k) hk]
    dsimp [H,D,N]
    exact_mod_cast (show h*2^h ≤ 3*n from aux.trans (Nat.mul_le_mul_left 3 prev.le))
  have base : 1 < (2:ℝ) := by norm_num
  have ld : Real.logb 2 D = H := by simp [H,D,Real.logb_pow]
  have ht : H ≤ T := ld ▸ Real.logb_le_logb_of_le base dpos dn
  have hD : H ≤ D := by dsimp [H,D];exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n:=h))
  have upperT : T ≤ 2*H := by
    have m := Real.logb_le_logb_of_le base npos hdn
    rw [Real.logb_mul hpos.ne' dpos.ne',ld] at m
    have q := Real.logb_le_logb_of_le base hpos hD
    rw [ld] at q
    dsimp [T];linarith
  have tpos := hpos.trans_le ht
  have scaledUpper : N/T ≤ D := (div_le_iff₀ tpos).mpr (by nlinarith [mul_le_mul_of_nonneg_right ht dpos.le])
  have scaledLower : D/8 ≤ N/T := (le_div_iff₀ tpos).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right upperT dpos.le])
  have approxHi := Real.logb_le_logb_of_le base (div_pos npos tpos) scaledUpper
  have approxLo := Real.logb_le_logb_of_le base (div_pos dpos (by norm_num)) scaledLower
  have eight : Real.logb 2 8 = 3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.logb_pow,Real.logb_self_eq_one base];norm_num
  rw [Real.logb_div npos.ne' tpos.ne',ld] at approxHi
  rw [Real.logb_div dpos.ne' (by norm_num),ld,eight,Real.logb_div npos.ne' tpos.ne'] at approxLo
  have cup : (cost t : ℝ)/N ≤ H := (div_le_iff₀ npos).mpr (by dsimp [N,H];exact_mod_cast high)
  have cdown : H-3 ≤ (cost t : ℝ)/N := by
    apply (le_div_iff₀ npos).mpr
    have fits' : 2^h ≤ n+1 := by omega
    have cl : H*(N+1-D) ≤ (cost t : ℝ) := by
      dsimp [H,N,D]
      exact_mod_cast low
    nlinarith
  change |(cost t : ℝ)/N - (T - Real.logb 2 T)| ≤ 3
  change T - Real.logb 2 T ≤ H at approxHi
  change H - 3 ≤ T - Real.logb 2 T at approxLo
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Pruning guesses outside a subinterval never increases their cost. -/
theorem restrict_strategy (s : Strategy) {a b x y : ℕ} (v : Valid a b s)
    (ax : a ≤ x) (yb : y ≤ b) : ∃ u, Valid x y u ∧ cost u ≤ cost s := by
  induction s generalizing a b x y with
  | leaf => exact ⟨.leaf,by change b≤a at v; change y≤x;omega,le_rfl⟩
  | guess p l r ihl ihr =>
    obtain ⟨_,_,vl,vr⟩ := v
    change ∃ u, Valid x y u ∧ cost u ≤ p+max (cost l) (cost r)
    by_cases small : p<x
    · obtain ⟨u,vu,cu⟩ := ihr vr (show p+1 ≤ x by omega) yb
      exact ⟨u,vu,by omega⟩
    by_cases large : y<p
    · obtain ⟨u,vu,cu⟩ := ihl vl ax (show y ≤ p-1 by omega)
      exact ⟨u,vu,by omega⟩
    obtain ⟨l',vl',cl⟩ := ihl vl ax le_rfl
    obtain ⟨r',vr',cr⟩ := ihr vr le_rfl yb
    exact ⟨.guess p l' r',⟨by omega,by omega,vl',vr'⟩,Nat.add_le_add_left (max_le_max cl cr) p⟩

noncomputable def C (a b : ℕ) : ℕ := sInf {k | ∃ t : Strategy, Valid a b t ∧ cost t=k}

theorem realizes {a b : ℕ} (ha : 0<a) : ∃ t : Strategy, Valid a b t ∧ cost t=C a b := by
  have power := Nat.lt_two_pow_self (n:=b+1)
  obtain ⟨u,vu,_⟩ := balanced b a b ha (by omega)
  apply Nat.sInf_mem (s:={k | ∃ t : Strategy, Valid a b t ∧ cost t=k})
  exact ⟨cost u,u,vu,rfl⟩

theorem C_le {a b : ℕ} {t : Strategy} (v : Valid a b t) : C a b ≤ cost t :=
  Nat.sInf_le (show cost t ∈ {k | ∃ s, Valid a b s ∧ cost s=k} from ⟨t,v,rfl⟩)

/-- Deleting the first answer saves between zero and its guessing price. -/
theorem delete_left {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    C (a+1) b ≤ C a b ∧ C a b ≤ a+C (a+1) b := by
  obtain ⟨s,vs,cs⟩ := realizes (b:=b) ha
  obtain ⟨t,vt,ct⟩ := restrict_strategy (x:=a+1) (y:=b) s vs (by omega) le_rfl
  obtain ⟨u,vu,cu⟩ := realizes (a:=a+1) (b:=b) (by omega)
  refine ⟨(C_le vt).trans (ct.trans cs.le),?_⟩
  have val : Valid a b (.guess a .leaf u) := ⟨le_rfl,hab,by change a-1≤a;omega,vu⟩
  simpa [cost,cu] using C_le val

private theorem short_lower (t : Strategy) (a b : ℕ) (v : Valid a b t) :
    (a<b → a≤cost t) ∧ (a+2≤b → a+1≤cost t) ∧ (a+3≤b → 2*a+2≤cost t) := by
  induction t generalizing a b with
  | leaf => simp only [Valid] at v;omega
  | guess p l r il ir =>
    obtain ⟨ap,pb,hl,hr⟩ := v
    obtain ⟨L,_,_⟩ := il _ _ hl
    obtain ⟨R,S,_⟩ := ir _ _ hr
    simp only [cost];omega

/-- On each four-answer interval both endpoint-deletion bounds are explicit,
and deletion attains the largest possible saving. -/
theorem four_answers {a : ℕ} (ha : 0<a) :
    C a (a+3) = 2*a+2 ∧ C (a+1) (a+3) = a+2 ∧
      ∀ p, (∃ t, Valid a (a+3) t ∧ cost t=C a (a+3) ∧ root t=some p) ↔
        p=a ∨ p=a+2 := by
  let s := Strategy.guess a .leaf (.guess (a+2) .leaf .leaf)
  let u := Strategy.guess (a+2) (.guess a .leaf .leaf) .leaf
  have vs : Valid a (a+3) s := by simp [s,Valid]
  have vu : Valid a (a+3) u := by simp [u,Valid]
  have cs : cost s=2*a+2 := by simp [s,cost];omega
  have cu : cost u=2*a+2 := by simp [u,cost];omega
  obtain ⟨t,vt,ct⟩ := realizes (b:=a+3) ha
  have first : C a (a+3)=2*a+2 := by
    have := (short_lower t _ _ vt).2.2 (by omega)
    have := C_le vs
    omega
  refine ⟨first,?_,fun p => ⟨?_,?_⟩⟩
  · have vl : Valid (a+1) (a+3) (.guess (a+2) .leaf .leaf) := by simp [Valid]
    have up := C_le vl
    simp only [cost,max_self,add_zero] at up
    have lo := (delete_left ha (show a≤a+3 by omega)).2
    omega
  · rintro ⟨v,hv,hc,hp⟩
    cases v with
    | leaf => cases hp
    | guess q l r =>
      change some q=some p at hp
      obtain rfl := Option.some.inj hp
      obtain ⟨aq,qb,vl,vr⟩ := hv
      rw [first] at hc
      change q+max (cost l) (cost r)=_ at hc
      have := (short_lower l _ _ vl).1
      have := (short_lower r _ _ vr).1
      omega
  · rintro (rfl|rfl)
    · exact ⟨s,vs,cs.trans first.symm,rfl⟩
    · exact ⟨u,vu,cu.trans first.symm,rfl⟩

#print axioms sandwich
#print axioms two_term
#print axioms delete_left
#print axioms four_answers
end WeightedSearch
