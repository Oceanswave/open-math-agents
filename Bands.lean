import Mathlib

namespace MinkowskiMidpoints

structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  deriving DecidableEq, Repr

def left (u : Cell) : Cell := ⟨u.a,u.b,u.a+u.c,u.b+u.d,2*u.j⟩
def right (u : Cell) : Cell := ⟨u.a+u.c,u.b+u.d,u.c,u.d,2*u.j+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.j*(12*u.d-5*u.c) ≤ 2^n*(4*u.d+u.c) ∧
    2^n*(4*u.b+u.a) ≤ (u.j+1)*(12*u.b-5*u.a))

def live : ℕ → List Cell
  | 0 => [⟨0,1,1,1,0⟩]
  | n+1 => ((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))


private theorem shape (n : ℕ) {u : Cell} (hu : u∈live n) :
    u.b ≤ Nat.fib (n+2) ∧ u.d ≤ Nat.fib (n+2) ∧
    u.b+u.d ≤ Nat.fib (n+3) ∧ 0<u.b ∧ 0<u.d ∧ u.a≤u.b ∧ u.c≤u.d := by
  induction n generalizing u with
  | zero =>
    simp [live] at hu
    subst u
    decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    obtain ⟨hb,hd,hs,bp,dp,ab,cd⟩ := ih hv
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> simp only [show n+1+2=n+3 by omega] <;> omega

private theorem gap (n : ℕ) (hn : 12≤n) : 12*Nat.fib (n+3)<2^(n+1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n lo ih =>
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

/-- At the mediant of each surviving cell the dyadic midpoint differs
from the target curve, at every depth. -/
theorem no_mediant_cross (n : ℕ) {u : Cell} (hu : u∈live n) :
    (2*u.j+1)*(12*(u.b+u.d)-5*(u.a+u.c)) ≠ 2^(n+1)*(4*(u.b+u.d)+(u.a+u.c)) := by
  by_cases small : n<12
  · have check : ∀ i : Fin 12, (live i.val).all (fun z =>
        (2*z.j+1)*(12*(z.b+z.d)-5*(z.a+z.c)) !=
        2^(i.val+1)*(4*(z.b+z.d)+(z.a+z.c)))=true := by decide +kernel
    exact bne_iff_ne.mp (List.all_eq_true.mp (check ⟨n,small⟩) u hu)
  · obtain ⟨_,_,hs,bp,dp,ab,cd⟩ := shape n hu
    have pos : 0<12*(u.b+u.d)-5*(u.a+u.c) := by omega
    intro eq
    have cop : (2^(n+1)).Coprime (2*u.j+1) :=
      (Nat.coprime_two_left.mpr (show Odd (2*u.j+1) from ⟨u.j,rfl⟩)).pow_left _
    have dvd : 2^(n+1) ∣ 12*(u.b+u.d)-5*(u.a+u.c) :=
      cop.dvd_mul_left.mp (eq ▸ dvd_mul_right _ _)
    have big := Nat.le_of_dvd pos dvd
    have lt := gap n (by omega)
    omega


/-- If both cells stay alive at successively finer levels around the same
dyadic boundary, the two outer endpoint discrepancies retain opposite
signs. Both discrepancies gain the midpoint discrepancy at each step. -/
private theorem fixed_boundary_dies (L M R : ℤ) (nz : M≠0) :
    ∃ k : ℕ, ¬(0≤L+(k:ℤ)*M ∧ R+(k:ℤ)*M≤0) := by
  by_cases positive : 0<M
  · refine ⟨R.natAbs+1,?_⟩
    rintro ⟨_,hi⟩
    have size : -R≤(R.natAbs:ℤ) := by simpa only [Int.natAbs_neg] using (show -R≤((-R).natAbs:ℤ) from Int.le_natAbs)
    have step : (1:ℤ)≤M := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((R.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le hi size
    omega
  · refine ⟨L.natAbs+1,?_⟩
    rintro ⟨lo,_⟩
    have size : L≤(L.natAbs:ℤ) := Int.le_natAbs
    have step : M≤(-1:ℤ) := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((L.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le lo size
    omega

theorem central_children_separate (n : ℕ) {u : Cell} (hu : u∈live n) :
    let J : ℤ := 2*(u.j:ℤ)+1
    let S : ℤ := 2^(n+1)
    let diff (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
    ∃ k : ℕ,
      ¬ (0≤diff ((u.a:ℤ)+k*(u.a+u.c:ℤ)) ((u.b:ℤ)+k*(u.b+u.d:ℤ)) ∧
           diff ((u.c:ℤ)+k*(u.a+u.c:ℤ)) ((u.d:ℤ)+k*(u.b+u.d:ℤ))≤0) := by
  dsimp only
  let J : ℤ := 2*(u.j:ℤ)+1
  let S : ℤ := 2^(n+1)
  let F (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
  have ne : F (u.a+u.c) (u.b+u.d)≠0 := by
    obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
    have h := no_mediant_cross n hu
    have pos : 5*(u.a+u.c) ≤ 12*(u.b+u.d) := by omega
    intro z
    apply h
    dsimp [F,J,S] at z
    zify [pos]
    linarith
  obtain ⟨k,h⟩ := fixed_boundary_dies (F u.a u.b) (F (u.a+u.c) (u.b+u.d)) (F u.c u.d) ne
  refine ⟨k,?_⟩
  have add (a b : ℤ) :
      F (a+k*(u.a+u.c:ℤ)) (b+k*(u.b+u.d:ℤ)) =
        F a b+k*F (u.a+u.c) (u.b+u.d) := by dsimp [F];ring
  change ¬(0≤F _ _ ∧ F _ _ ≤0)
  rw [add,add]
  exact h


/-- Exact target ordinates at the Stern–Brocot endpoints. -/
def ordinate (a b : ℕ) : ℚ := (4*(b:ℚ)+a)/(12*b-5*a)

private theorem ordinate_le {a b c d : ℕ} (hb : 0<b) (hd : 0<d)
    (ab : a≤b) (cd : c≤d) (ac : a*d≤b*c) : ordinate a b≤ordinate c d := by
  have bd : (0:ℚ)<12*b-5*a := sub_pos.mpr (by exact_mod_cast (show 5*a<12*b by omega))
  have dd : (0:ℚ)<12*d-5*c := sub_pos.mpr (by exact_mod_cast (show 5*c<12*d by omega))
  apply (div_le_div_iff₀ bd dd).mpr
  have h : (a:ℚ)*d≤b*c := by exact_mod_cast ac
  nlinarith

private theorem ordered (n : ℕ) {u : Cell} (hu : u∈live n) : u.a*u.d≤u.b*u.c := by
  induction n generalizing u with
  | zero => simp [live] at hu;subst u;decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    have ord := ih hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> nlinarith

def band (n : ℕ) (u : Cell) : Prop :=
  (u.j:ℚ)≤2^n*ordinate u.a u.b ∧ 2^n*ordinate u.c u.d≤u.j+1

private theorem band_possible {n : ℕ} {u : Cell} (ord : u.a*u.d≤u.b*u.c)
    (hb : 0<u.b) (hd : 0<u.d) (ab : u.a≤u.b) (cd : u.c≤u.d)
    (h : band n u) : possible n u=true := by
  have m := mul_le_mul_of_nonneg_left (ordinate_le hb hd ab cd ord) (show (0:ℚ)≤2^n by positivity)
  obtain ⟨hl,hr⟩ := h
  simp only [possible,decide_eq_true_eq]
  have d1 : (0:ℚ)<12*u.d-5*u.c := sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega))
  have b1 : (0:ℚ)<12*u.b-5*u.a := sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega))
  have ub := hl.trans m
  have lb := m.trans hr
  dsimp only [ordinate] at ub lb
  rw [← mul_div_assoc] at ub lb
  have ub' := (le_div_iff₀ d1).mp ub
  have lb' := (div_le_iff₀ b1).mp lb
  constructor
  · zify [show 5*u.c≤12*u.d by omega]
    exact_mod_cast ub'
  · zify [show 5*u.a≤12*u.b by omega]
    exact_mod_cast lb'

/-- At least one surviving cell encloses the curve between its bottom and top
ordinates. Select the child dictated by the target value at the mediant. -/
theorem live_has_band (n : ℕ) : ∃ u∈live n, band n u := by
  induction n with
  | zero => exact ⟨⟨0,1,1,1,0⟩,by simp [live],by norm_num [band,ordinate]⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n hu
    have ord := ordered n hu
    have append {v : Cell} (child : v=left u ∨ v=right u) (good : band (n+1) v) : v∈live (n+1) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨u,hu,?_⟩,?_⟩
      · simpa only [List.mem_cons,List.not_mem_nil,or_false] using child
      · apply band_possible _ _ _ _ _ good
        all_goals rcases child with rfl|rfl <;> dsimp [left,right] <;> first | omega | nlinarith
    obtain ⟨hl,hr⟩ := h
    by_cases cut : 2^(n+1)*ordinate (u.a+u.c) (u.b+u.d)≤2*(u.j:ℚ)+1
    · have b : band (n+1) (left u) := by
        dsimp [band,left];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨left u,append (Or.inl rfl) b,b⟩
    · have b : band (n+1) (right u) := by
        dsimp [band,right];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨right u,append (Or.inr rfl) b,b⟩


/-- The descendants directly on either side of the original mediant. -/
def adjacentLeft (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+k*(u.a+u.c),u.b+k*(u.b+u.d),u.a+u.c,u.b+u.d,2^k*(2*u.j+1)-1⟩
def adjacentRight (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+u.c,u.b+u.d,u.c+k*(u.a+u.c),u.d+k*(u.b+u.d),2^k*(2*u.j+1)⟩

theorem left_zero (u : Cell) : adjacentLeft u 0=left u := by
  simp [adjacentLeft,left]
theorem right_zero (u : Cell) : adjacentRight u 0=right u := by
  simp [adjacentRight,right]

theorem next_inward (u : Cell) (k : ℕ) :
    right (adjacentLeft u k)=adjacentLeft u (k+1) ∧
    left (adjacentRight u k)=adjacentRight u (k+1) := by
  have pos : 0<2^k*(2*u.j+1) := by positivity
  have ordinal : 2*(2^k*(2*u.j+1)-1)+1=2^(k+1)*(2*u.j+1)-1 := by
    rw [pow_succ,show 2^k*2*(2*u.j+1)=2*(2^k*(2*u.j+1)) by ring];omega
  simp only [right,left,adjacentLeft,adjacentRight,Cell.mk.injEq,ordinal]
  constructor <;> repeat' apply And.intro
  all_goals first | trivial | rfl | (rw [pow_succ];ring) | ring

private theorem members_possible {n : ℕ} {z : Cell} (h : z∈live (n+1)) :
    possible (n+1) z=true := (List.mem_filter.mp h).2

/-- A split can never persist for all subsequent refinements at one and the
same boundary, regardless of how many other cells survive elsewhere. -/
theorem pair_eventually_removed (n : ℕ) {u : Cell} (hu : u∈live n) :
    ∃ k : ℕ, ¬(adjacentLeft u k∈live (n+1+k) ∧ adjacentRight u k∈live (n+1+k)) := by
  obtain ⟨k,excluded⟩ := central_children_separate n hu
  obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
  have subs : k*(u.a+u.c) ≤ k*(u.b+u.d) := Nat.mul_le_mul_left _ (Nat.add_le_add ab cd)
  have low : 5*(u.a+k*(u.a+u.c)) ≤ 12*(u.b+k*(u.b+u.d)) := by omega
  have high : 5*(u.c+k*(u.a+u.c)) ≤ 12*(u.d+k*(u.b+u.d)) := by omega
  have pos : 0<2^k*(2*u.j+1):=by positivity
  have scale : 0<2^k := Nat.two_pow_pos k
  refine ⟨k,?_⟩
  rintro ⟨l,r⟩
  rw [show n+1+k=n+k+1 by omega] at l r
  have hl := (members_possible l)
  have hr := (members_possible r)
  simp only [possible,adjacentLeft] at hl
  simp only [possible,adjacentRight] at hr
  have il:=(of_decide_eq_true hl).2
  have ir:=(of_decide_eq_true hr).1
  rw [Nat.sub_add_cancel pos] at il
  have scaling : (2:ℕ)^(n+k+1)=2^k*2^(n+1) := by rw [← pow_add];congr 1;omega
  rw [scaling,mul_assoc,mul_assoc] at il ir
  have kl := Nat.le_of_mul_le_mul_left il scale
  have kr := Nat.le_of_mul_le_mul_left ir scale
  zify [low] at kl
  zify [high] at kr
  apply excluded
  constructor <;> linarith



private theorem necessary {n : ℕ} {u : Cell} (h : u∈live n) (hn : 0<n) :
    (u.j:ℚ)≤2^n*ordinate u.c u.d ∧ 2^n*ordinate u.a u.b≤u.j+1 := by
  obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n h
  have hp : possible n u=true := by
    cases n with
    | zero => omega
    | succ n => exact members_possible h
  have ret := of_decide_eq_true hp
  change _ ∧ _ at ret
  obtain ⟨lc,rc⟩ := ret
  dsimp only [ordinate]
  rw [← mul_div_assoc,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega)))).mpr
    zify [show 5*u.c≤12*u.d by omega] at lc
    exact_mod_cast lc
  · apply (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega)))).mpr
    zify [show 5*u.a≤12*u.b by omega] at rc
    exact_mod_cast rc

private theorem exterior_removed {n : ℕ} {l r : Cell} (hn : 0<n) (hl : l∈live n)
    (hr : r∈live n) (next : l.j+1=r.j)
    (thin : 2^(n+1)*(ordinate r.c r.d-ordinate l.a l.b)<1) :
    left l ∉live (n+1) ∧ right r ∉live (n+1) := by
  have low := (necessary hl hn).2
  have high := (necessary hr hn).1
  have index : (l.j:ℚ)+1=r.j := by exact_mod_cast next
  rw [pow_succ,mul_sub] at thin
  constructor
  · intro bad
    have bound := (necessary bad (by omega)).2
    dsimp only [left] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith
  · intro bad
    have bound := (necessary bad (by omega)).1
    dsimp only [right] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith


private theorem nonempty_front (n : ℕ) : live n≠[] := by
  obtain ⟨u,hu,_⟩ := live_has_band n
  intro e
  simp [e] at hu

private theorem two_filter {α : Type*} (a b : α) (p : α → Bool)
    (ne : [a,b].filter p≠[]) (one : ([a,b].filter p).length≠1) :
    [a,b].filter p=[a,b] := by
  cases ha : p a <;> cases hb : p b <;> simp_all

/-- The remaining infinite-depth claim follows from a local upper bound
on the target's variation across a competing pair. -/
theorem returns_of_thin (thin : ∀ m : ℕ, 90 ≤ m → ∀ l r : Cell, live m=[l,r] →
    l.j+1=r.j → 2^(m+1)*(ordinate r.c r.d-ordinate l.a l.b)<1)
    (n : ℕ) (base : 90≤n) (one : (live n).length=1) :
    ∃ m : ℕ, n < m ∧ (live m).length=1 := by
  by_contra! stuck
  obtain ⟨u,atn⟩ := List.length_eq_one_iff.mp one
  have member : u∈live n := by simp [atn]
  have start : live (n+1)=[left u,right u] := by
    have form : live (n+1)=[left u,right u].filter (possible (n+1)) := by simp [live,atn]
    apply form.trans
    apply two_filter
    · rw [←form];exact nonempty_front _
    · rw [←form];exact stuck _ (by omega)
  have fixed : ∀ k : ℕ, live (n+1+k)=[adjacentLeft u k,adjacentRight u k] := by
    intro k
    induction k with
    | zero => simpa [left_zero,right_zero] using start
    | succ k ih =>
      let m:=n+1+k
      let l:=adjacentLeft u k
      let r:=adjacentRight u k
      change live m=[l,r] at ih
      have hl : l∈live m := by simp [ih]
      have hr : r∈live m := by simp [ih]
      have next : l.j+1=r.j := by
        dsimp [l,r,adjacentLeft,adjacentRight]
        exact Nat.sub_add_cancel (show 0 < 2^k*(2*u.j+1) by positivity)
      have bound := thin m (by dsimp [m];omega) l r ih next
      obtain ⟨exl,exr⟩ := exterior_removed (by dsimp [m];omega) hl hr next bound
      have form : live (m+1)=[left l,right l,left r,right r].filter (possible (m+1)) := by
        simp [live,ih]
      have noleft : possible (m+1) (left l)=false := by
        by_contra! bad
        apply exl
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have noright : possible (m+1) (right r)=false := by
        by_contra! bad
        apply exr
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have middle : live (m+1)=[right l,left r].filter (possible (m+1)) := by
        rw [form]
        cases a : possible (m+1) (right l) <;> cases b : possible (m+1) (left r) <;>
          simp [noleft,noright,a,b]
      obtain ⟨le,ri⟩ := next_inward u k
      change right l=_ at le
      change left r=_ at ri
      change live (m+1)=_
      rw [←le,←ri,middle]
      apply two_filter
      · rw [←middle];exact nonempty_front _
      · rw [←middle];exact stuck _ (by dsimp [m];omega)
  obtain ⟨k,removed⟩ := pair_eventually_removed n member
  exact removed ⟨by simp [fixed],by simp [fixed]⟩

end MinkowskiMidpoints
