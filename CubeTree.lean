import TinyCore
namespace PowerfulEuclid.Cube
inductive Tree where
  | nil
  | leaf (v : ℕ)
  | node (a b : Tree)

def Tree.prod : Tree → ℕ
  | .nil => 1
  | .leaf e => e
  | .node a b => a.prod*b.prod

def Tree.contains (e : ℕ) : Tree → Prop
  | .nil => False
  | .leaf z => e=z
  | .node a b => a.contains e ∨ b.contains e

def join : Tree → Tree → Tree
  | .nil,t => t
  | t,.nil => t
  | a,b => .node a b

theorem at_join {e : ℕ} {a b : Tree} (h : a.contains e ∨ b.contains e) : (join a b).contains e := by
  cases a <;> cases b <;> simp_all [join,Tree.contains]

theorem divides {e : ℕ} {t : Tree} (h : t.contains e) : e ∣ t.prod := by
  induction t with
  | nil => exact False.elim h
  | leaf z => exact (show e=z from h) ▸ dvd_rfl
  | node a b ia ib =>
    rcases h with ha|hb
    · exact dvd_mul_of_dvd_left (ia ha) _
    · exact dvd_mul_of_dvd_right (ib hb) _

def sift (p : ℕ) := decide (2 ≤ p) && ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ).all
  (fun d => decide (2 ≤ d → d < p → p%d ≠ 0))

theorem prime_sift {p : ℕ} (hp : p.Prime) : sift p=true := by
  apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp.two_le,?_⟩
  apply List.all_eq_true.mpr
  intro d _;apply decide_eq_true;intro lo small zero
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero) with h|h <;> omega

def build (limit : ℕ) : ℕ → ℕ → Tree
  | 0, start =>
    let p:=8*start+1
    if p ≤ limit && sift p then .leaf p else .nil
  | k+1, start =>
    if limit < 8*start+1 then .nil else
    join (build limit k start) (build limit k (start+2^k))

theorem inside {p cap i : ℕ} (hp : p.Prime) (mod : p=8*i+1) (hi : p ≤ cap) (k start : ℕ)
    (lo : start ≤ i) (right : i < start+2^k) : (build cap k start).contains p := by
  induction k generalizing start with
  | zero =>
    have eq : i=start := by norm_num at right; omega
    subst start
    simp [build,←mod,hi,prime_sift hp,Tree.contains]
  | succ k ih =>
    have active : ¬cap < 8*start+1 := by omega
    rw [build,if_neg active];apply at_join
    by_cases mid : i < start+2^k
    · exact Or.inl (ih _ lo mid)
    · apply Or.inr (ih _ (by omega) _)
      rw [pow_succ] at right
      omega

def walk (m g : ℕ) : Tree → Bool
  | .nil => false
  | .leaf e =>
    let q:=m/(e^3)
    decide (m%(e^3)=0 ∧ (Nat.sqrt q)^2=q)
  | .node a b =>
    let h:=Nat.gcd g (a.prod*b.prod)
    if h=1 then false else walk m h a || walk m h b

theorem hit {e m k g : ℕ} {t : Tree} (nontrivial : 1 < e) (hm : m=e^3*k^2) (hd : e ∣ g)
    (atTree : t.contains e) : walk m g t=true := by
  induction t generalizing g with
  | nil => exact False.elim atTree
  | leaf z =>
    obtain rfl : e=z := atTree
    have ep : 0 < e^3 := pow_pos (by omega) _
    simp [walk,hm,Nat.mul_div_cancel_left _ ep]
  | node a b ia ib =>
    have dw := Nat.dvd_gcd hd (divides (t:=.node a b) atTree)
    change e ∣ Nat.gcd g (a.prod*b.prod) at dw
    have nz : Nat.gcd g (a.prod*b.prod) ≠ 1 := by
      intro eq;rw [eq] at dw;have := Nat.le_of_dvd (by decide : 0<1) dw;omega
    rw [walk,if_neg nz,Bool.or_eq_true]
    rcases atTree with ha|hb
    · exact Or.inl (ia dw ha)
    · exact Or.inr (ib dw hb)
end PowerfulEuclid.Cube

