import Mathlib

namespace ArrowComparison

/-- Rank zero is multiplication, rank one exponentiation. -/
def up (a : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun n => a*n
  | r+1 => fun n => (up a r)^[n] 1

@[simp] theorem seed (a r : ℕ) : up a (r+1) 0 = 1 := rfl

theorem step (a r n : ℕ) : up a (r+1) (n+1) = up a r (up a (r+1) n) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem one (a r : ℕ) : up a r 1 = a := by
  induction r with
  | zero => simp [up]
  | succ r ih => simp [step, ih]

theorem rank_one (a n : ℕ) : up a 1 n = a^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, pow_succ]; exact Nat.mul_comm ..

theorem agrees_with_hyperoperation (a r n : ℕ) : up a r n = hyperoperation (r+2) a n := by
  induction r generalizing n with
  | zero => simp [up]
  | succ r ih =>
    induction n with
    | zero => exact (hyperoperation_ge_three_eq_one r a).symm
    | succ n hn => rw [step, ih, hn, hyperoperation_recursion (r+2) a n]

private theorem two_n (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => cases n with
    | zero => decide
    | succ n => rw [pow_succ]; omega

theorem doubles {a : ℕ} (ha : 2 ≤ a) (r n : ℕ) : 2*n ≤ up a r n := by
  induction r generalizing n with
  | zero => exact Nat.mul_le_mul_right n ha
  | succ r ih =>
    apply (two_n n).trans
    induction n with
    | zero => rfl
    | succ n hn => rw [step,pow_succ]; have := ih (up a (r+1) n); omega

theorem height_bound {a : ℕ} (ha : 2 ≤ a) (r n : ℕ) : 2^n ≤ up a (r+1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,pow_succ]; have := doubles ha r (up a (r+1) n); omega

theorem height_strict {a : ℕ} (ha : 2 ≤ a) (r : ℕ) : StrictMono (up a r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases r with
  | zero => change a*n < a*(n+1); nlinarith
  | succ r => rw [step]; have := doubles ha r (up a (r+1) n)
              have := height_bound ha r n; have := Nat.two_pow_pos n; omega

theorem base_strict {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (r n : ℕ) (hn : 0 < n) :
    up a r n < up b r n := by
  induction r generalizing n with
  | zero => exact Nat.mul_lt_mul_of_pos_right hab hn
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      induction n with
      | zero => simpa using hab
      | succ n hind =>
        rw [step a r (n+1), step b r (n+1)]
        apply (ih _ (lt_of_lt_of_le (Nat.two_pow_pos _) (height_bound ha r _))).trans_le
        exact (height_strict (ha.trans hab.le) r).monotone ((hind (by omega)).le)

private theorem rank_two_twos (r : ℕ) : up 2 r 2 = 4 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [step 2 r 1, one] using ih

/-- Large ranks exceed the cap apart from the fixed inputs of height zero, one, and `2 ↑ʳ 2`. -/
theorem rank_bound {a : ℕ} (ha : 2 ≤ a) (r n : ℕ) (hn : 2 ≤ n) (h : 3 ≤ a ∨ 3 ≤ n) :
    2^r ≤ up a (r+1) n := by
  rcases h with ha' | hn'
  · apply le_trans _ ((height_strict ha _).monotone hn)
    induction r with
    | zero => exact (by decide : 2^0 ≤ 2*2).trans (doubles ha 1 2)
    | succ r ih =>
      rw [step a (r+1) 1, one, pow_succ]
      have h3 := (height_strict ha (r+1)).monotone ha'
      have hd := doubles ha r (up a (r+1) 2)
      rw [← step a r 2] at hd
      change 2 * up a (r+1) 2 ≤ up a (r+1) 3 at hd
      omega
  · apply le_trans _ ((height_strict ha _).monotone hn')
    induction r with
    | zero => exact (by decide : 2^0 ≤ 2*3).trans (doubles ha 1 3)
    | succ r ih =>
      rw [step a (r+1) 2, pow_succ]
      have h4 : 4 ≤ up a ((r+1)+1) 2 := doubles ha _ 2
      have hm := (height_strict ha (r+1)).monotone h4
      have hd := doubles ha r (up a (r+1) 3)
      rw [← step a r 3] at hd
      change 2 * up a (r+1) 3 ≤ up a (r+1) 4 at hd
      omega

/-- Return the cached entry at small indices; every later entry has already reached `cap`. -/
private def lookup (cap : ℕ) (row : Array ℕ) (n : ℕ) := row[n]?.getD cap

private def cache (width : ℕ) (f : ℕ → ℕ) := Array.ofFn (fun i : Fin width => f i)

private theorem cache_eq (cap t : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    lookup cap (cache t f) n = if n < t then f n else cap := by
  unfold cache lookup
  by_cases h : n < t <;> simp [h]

private def table (a cap t : ℕ) : ℕ → Array ℕ
  | 0 => cache t fun n => min cap (a^n)
  | r+1 =>
    let prev := table a cap t r
    cache t fun n => (lookup cap prev)^[n] (min cap 1)

private theorem clip_arg {a : ℕ} (ha : 2 ≤ a) (cap r n : ℕ) :
    min cap (up a r (min cap n)) = min cap (up a r n) := by
  rcases le_total n cap with h | h
  · rw [min_eq_right h]
  · have hcap : cap ≤ up a r cap := by have := doubles ha r cap; omega
    have hn : cap ≤ up a r n := by have := doubles ha r n; omega
    rw [min_eq_left h, min_eq_left hcap, min_eq_left hn]

private theorem table_correct {a : ℕ} (ha : 2 ≤ a) (cap t : ℕ) (ht : cap ≤ 2^t) (r n : ℕ) :
    lookup cap (table a cap t r) n = min cap (up a (r+1) n) := by
  have big (j k : ℕ) (hk : t ≤ k) : cap ≤ up a (j+1) k :=
    (ht.trans (Nat.pow_le_pow_right (by decide) hk)).trans (height_bound ha j k)
  induction r generalizing n with
  | zero =>
    rw [table, cache_eq]
    split
    · rw [rank_one]
    · rename_i hn; exact (min_eq_left (big 0 n (by omega))).symm
  | succ r ih =>
    rw [table, cache_eq]
    split
    · rename_i hn
      clear hn
      induction n with
      | zero => rfl
      | succ n hind => rw [Function.iterate_succ_apply', hind, ih, clip_arg ha, step a (r+1) n]
    · rename_i hn; exact (min_eq_left (big (r+1) n (by omega))).symm

/-- Exact below the cap, with logarithmic cutoffs in rank and height. -/
def capped (a rank n cap : ℕ) : ℕ :=
  match rank with
  | 0 => min cap (a*n)
  | r+1 =>
    if n = 0 then min cap 1 else if n = 1 then min cap a else
    if a = 2 ∧ n = 2 then min cap 4 else if cap ≤ a then cap else
    let width := Nat.log 2 cap + 1
    if width ≤ r then cap else lookup cap (table a cap width r) n

theorem capped_correct {a : ℕ} (ha : 2 ≤ a) (rank n cap : ℕ) :
    capped a rank n cap = min cap (up a rank n) := by
  cases rank with
  | zero => rfl
  | succ r =>
    simp only [capped]
    split
    · rename_i h; simp [h]
    split
    · rename_i h; simp [h]
    split
    · rename_i h; obtain ⟨rfl,rfl⟩ := h; rw [rank_two_twos]
    split
    · rename_i h; apply (min_eq_left _).symm
      have hm := (height_strict ha (r+1)).monotone (show 1 ≤ n by omega)
      simpa only [one] using h.trans (by simpa only [one] using hm)
    have ht := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) cap).le
    split
    · rename_i h; apply (min_eq_left _).symm
      exact (ht.trans (Nat.pow_le_pow_right (by decide) h)).trans (rank_bound ha r n (by omega) (by omega))
    · exact table_correct ha cap _ ht r n

structure Expression where
  base : ℕ
  rank : ℕ
  height : ℕ
  valid : 2 ≤ base

def Expression.value (x : Expression) := up x.base x.rank x.height

def Expression.clip (x : Expression) (cap : ℕ) := capped x.base x.rank x.height cap

private theorem clip_spec (x : Expression) (cap : ℕ) : x.clip cap = min cap x.value :=
  capped_correct x.valid _ _ _

private theorem decreases (x y : Expression) (cap : ℕ) (h : x.clip cap = cap ∧ y.clip cap = cap) :
    min x.value y.value + 1 - (cap+1)^2 < min x.value y.value + 1 - cap := by
  simp only [clip_spec] at h
  have hg : cap < (cap+1)^2 := by nlinarith
  omega

/-- Increase the cap only while both results are saturated. The exact values occur only
in the termination proof; evaluation uses the bounded tables. -/
def compareFrom (x y : Expression) (cap : ℕ) : Ordering :=
  let u := x.clip cap
  let v := y.clip cap
  if h : u = cap ∧ v = cap then compareFrom x y ((cap+1)^2) else compare u v
termination_by min x.value y.value + 1 - cap
decreasing_by exact decreases x y cap h

private theorem compare_clip (a b cap : ℕ) (h : ¬ (min cap a = cap ∧ min cap b = cap)) :
    compare (min cap a) (min cap b) = compare a b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [Nat.compare_eq_lt.mpr hab, Nat.compare_eq_lt]; omega
  · simp
  · rw [Nat.compare_eq_gt.mpr hab, Nat.compare_eq_gt]; omega

theorem compare_correct (x y : Expression) (cap : ℕ) : compareFrom x y cap = compare x.value y.value := by
  induction cap using (measure (fun c => min x.value y.value + 1 - c)).wf.induction with
  | h cap ih =>
    rw [compareFrom]
    split
    · rename_i h; exact ih _ (decreases x y cap h)
    · rename_i h; simpa only [clip_spec] using compare_clip x.value y.value cap (by simpa [clip_spec] using h)

/-- Dropping one arrow is exact at height two for every base, and at height three for base two. -/
def simplify (x : Expression) : Expression :=
  match x.rank with
  | 0 => x
  | r+1 =>
    if x.height = 2 then
      if x.base = 2 then ⟨2,0,2,by decide⟩ else ⟨x.base,r,x.base,x.valid⟩
    else if x.base = 2 ∧ x.height = 3 then ⟨2,r,4,by decide⟩ else x

theorem simplify_value (x : Expression) : (simplify x).value = x.value := by
  obtain ⟨a,r,n,ha⟩ := x
  cases r with
  | zero => rfl
  | succ r =>
    simp only [simplify]
    split
    · rename_i h; subst n
      split
      · rename_i h; subst a; exact (rank_two_twos _).symm
      · change up a r a = up a (r+1) 2; rw [step a r 1, one]
    split
    · rename_i h; obtain ⟨rfl,rfl⟩ := h
      change up 2 r 4 = up 2 (r+1) 3; rw [step 2 r 2, rank_two_twos]
    · rfl

/-- The common base-and-rank and common rank-and-height cases need no bounded search. -/
private def compareSimple (x y : Expression) : Ordering :=
  if x.base = y.base ∧ x.rank = y.rank then compare x.height y.height
  else if x.rank = y.rank ∧ x.height = y.height ∧ x.height ≠ 0 then compare x.base y.base
  else compareFrom x y 2

private theorem compare_preserved {a b u v : ℕ} (hlt : a < b → u < v)
    (heq : a = b → u = v) (hgt : b < a → v < u) : compare a b = compare u v := by
  rcases lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (hlt h)]
  · rw [heq h, h]; simp
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (hgt h)]

private theorem compareSimple_correct (x y : Expression) : compareSimple x y = compare x.value y.value := by
  obtain ⟨a,r,n,ha⟩ := x
  obtain ⟨b,s,m,hb⟩ := y
  unfold compareSimple
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h
    apply compare_preserved
    · exact fun h => height_strict ha r h
    · exact fun h => congrArg (up a r) h
    · exact fun h => height_strict ha r h
  split
  · rename_i h; obtain ⟨rfl,rfl,hn⟩ := h
    apply compare_preserved
    · exact fun h => base_strict ha h r n (Nat.pos_of_ne_zero hn)
    · rintro rfl; rfl
    · exact fun h => base_strict hb h r n (Nat.pos_of_ne_zero hn)
  · exact compare_correct _ _ _

def compareUp (x y : Expression) := compareSimple (simplify x) (simplify y)

theorem compareUp_correct (x y : Expression) : compareUp x y = compare x.value y.value := by
  simp only [compareUp, compareSimple_correct, simplify_value]

#eval compareUp ⟨2,3,3,by decide⟩ ⟨7,2,2,by decide⟩
#eval compareUp ⟨2,2,4,by decide⟩ ⟨7,2,2,by decide⟩
#eval compareUp ⟨2,10^12,3,by decide⟩ ⟨7,2,2,by decide⟩
#eval compareUp ⟨2,10^12+1,3,by decide⟩ ⟨2,10^12,4,by decide⟩
#print axioms compareUp_correct
#print axioms compare_correct
#print axioms capped_correct
end ArrowComparison
